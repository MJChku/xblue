// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include <cstring>
#include "routing/search/walk_mask.hpp"
#include "routing/refine/vacancy_menu.hpp"

namespace routing {
MaskGeometry::MaskGeometry(int threads){
    const auto& g=repairGrid;
    size_t count=0;for(auto& n:nets)count+=n.sink.size();
    if(g.index.empty() || count*size_t(g.size)>90000000)return;
    heuristic.resize(V);steps.resize(L);
    for(int z=0;z<L;++z)for(int j=0;j<12;++j)steps[z][j]=j%6<4?ld[z]:via;
    #pragma omp parallel for num_threads(threads) schedule(dynamic)
    for(int n=0;n<N;++n)for(int t:nets[n].sink){
        auto& row=heuristic[t];row.resize(g.size);
        for(int v=0;v<V;++v)row[g.index[v]]=min(65535,lower(v,t));
    }
}
void OpenNeighbors::set(int c,bool value){
    if(open[c]==value)return;
    open[c]=value;
    for(int i=0;i<6;++i)neighbors[c-repairGrid.dir[i]]^=1u<<i;
}
void OpenNeighbors::sync(Worker& w,const VacancyMenu* menu){
    const auto& g=repairGrid;
    auto allowed=[&](int v){
        int m=w.a.owner[v];
        return m<0 || (menu && pin[v]<0 && menu->owner[v]==m && menu->releaseCost[v]!=INT_MAX);
    };
    if(open.empty() || (menu && generation!=menu->generation)){
        open.assign(g.size,0);neighbors.assign(g.size,0);
        for(int v=0;v<V;++v)open[g.index[v]]=allowed(v);
        // Contiguous rows let the compiler vectorize all six occupancy tests.
        for(int v=0;v<V;v+=W){
            int start=g.index[v];
            #pragma omp simd
            for(int x=0;x<W;++x){
                int c=start+x;
                neighbors[c]=open[c-1] | (open[c+1]<<1) |
                    (open[c-g.stride]<<2) | (open[c+g.stride]<<3) |
                    (open[c-g.plane]<<4) | (open[c+g.plane]<<5);
            }
        }
        snapshot=w.a.trees;if(menu)generation=menu->generation;
        return;
    }
    for(int n=0;n<N;++n)if(snapshot[n]!=w.a.trees[n]){
        for(auto [v,p]:snapshot[n]->edges)set(g.index[v],allowed(v));
        for(auto [v,p]:w.a.trees[n]->edges)set(g.index[v],allowed(v));
        snapshot[n]=w.a.trees[n];
    }
}
void OpenNeighbors::syncGrants(Worker& w,int n,const VacancyMenu* menu){
    const bool fresh=open.empty() || (menu && generation!=menu->generation);
    if(!fresh && revision==w.a.revision && n==receiver &&
       (menu || memcmp(group.data(),w.groupIndex.data(),N*sizeof(int))==0))return;
    auto granted=[&](int m){return m==n?2:!menu && w.groupIndex[m]>=0?1:0;};
    auto allowed=[&](int v){
        int m=w.a.owner[v];
        if(m<0 || m==n)return true;
        if(pin[v]>=0)return false;
        return menu?(menu->owner[v]==m && menu->releaseCost[v]!=INT_MAX):w.groupIndex[m]>=0;
    };
    const auto& g=repairGrid;
    if(fresh){
        // Start with ordinary vacancies and release cells, then grant this group.
        sync(w,menu);
        for(int m=0;m<N;++m)if(granted(m))
            for(auto [v,p]:w.a.trees[m]->edges)set(g.index[v],allowed(v));
    }else for(int m=0;m<N;++m){
        bool changed=snapshot[m]!=w.a.trees[m];
        int previous=m==receiver?2:!menu && group[m]>=0?1:0;
        if(!changed && granted(m)==previous)continue;
        if(changed){
            for(auto [v,p]:snapshot[m]->edges)set(g.index[v],allowed(v));
            snapshot[m]=w.a.trees[m];
        }
        for(auto [v,p]:w.a.trees[m]->edges)set(g.index[v],allowed(v));
    }
    revision=w.a.revision;receiver=n;
    if(!menu)group=w.groupIndex;
}
void MaskSearch::ensure(){
    if(ready || !context)return;
    active->syncGrants(*context,netContext,menuContext);ready=true;
    for(int v:deferredBans)set(v,false);
}
void MaskSearch::set(int v,bool value){
    if(context && !ready){deferredBans.push_back(v);return;}
    int cell=repairGrid.index[v];
    if(active->open[cell]==value)return;
    undo.push_back(cell);active->set(cell,value);
}
void MaskSearch::begin(Worker& w,int n,const VacancyMenu* menu,const vector<int>& bans,
                       const Worker::GroupRoutes& obstacles){
    active=menu?&request:&physical;
    if(config.WALKFAST==12 || (config.WALKFAST==13 || config.WALKFAST==14)){
        context=&w;netContext=n;menuContext=menu;ready=false;
        deferredBans.assign(bans.begin(),bans.end());
        for(auto& t:obstacles)if(t)for(auto [v,p]:t->edges)deferredBans.push_back(v);
        return;
    }
    active->sync(w,menu);
    auto grant=[&](int m){
        for(auto [v,p]:w.a.trees[m]->edges)if(pin[v]<0 || pin[v]==n)set(v,true);
    };
    if(menu)grant(n);
    else for(int m=0;m<N;++m)if(w.groupIndex[m]>=0)grant(m);
    for(int v:bans)set(v,false);
    for(auto& t:obstacles)if(t)for(auto [v,p]:t->edges)set(v,false);
}
void MaskSearch::end(){
    for(auto it=undo.rbegin();it!=undo.rend();++it)active->set(*it,!active->open[*it]);
    undo.clear();active=nullptr;context=nullptr;
}

template<bool Request>
bool MaskSearch::path(Worker& w,int n,const Edges& sources,int target,int cap,int rot,
                      const VacancyMenu* menu,int divisor,vector<int>* path){
    if(cap<0)return false;
    const bool incremental=config.WALKFAST==10 || config.WALKFAST==12;
    const bool guided=(config.WALKFAST==13 || config.WALKFAST==14);
    const bool budgeted=config.WALKFAST==9;
    if constexpr(!Request){
        if((guided || budgeted || incremental) && w.a.depth[target]<cap){
            int v=target;
            while(w.groupTree[v]!=w.treeStamp && w.groupBan[v]!=w.banStamp && w.a.parent[v]>=0)
                v=w.a.parent[v];
            if(w.groupTree[v]==w.treeStamp)cap=min(cap,w.groupDepth[v]+w.a.depth[target]-w.a.depth[v]);
        }
    }
    int root=nets[n].root;
    int spanXY=abs(px[target]-px[root])+abs(py[target]-py[root])+abs(pz[target]-pz[root]);
    uint64_t expansionLimit=UINT64_MAX;
    if(budgeted){
        // Preserve a broad-search sample. Both the fast and broad searches
        // use the full board and the same physical acceptance test.
        expansionLimit=8*(spanXY+L)+2*sources.size();
        if((n+rot+w.banStamp+omp_get_thread_num())%8==0)expansionLimit*=8;
    }
    const auto& g=repairGrid;
    const uint32_t span=2u*(unsigned(cap)+2u);
    if(label.empty() || cursor<span){
        label.assign(g.size,UINT32_MAX);parent.resize(g.size);cursor=UINT32_MAX;
    }
    // Every label from an older call exceeds every current open label.
    // Closed labels lie below base and retain their distance for traceback.
    uint32_t base=cursor-cap-2;cursor-=span;
    if(int(head.size())<=cap)head.resize(cap+1);
    fill_n(head.begin(),cap+1,-1);tickets.clear();
    int lo=cap+1,hi=-1;
    const uint16_t* h=grid.heuristic[target].data();
    int optimum=tileWave?tileWave->search(w,n,sources,target,cap,*active,menu,divisor):-2;
    if(optimum==-1)return false;
    if(optimum>=0)cap=optimum;
    QueryBound proof(w,n,target,cap,menu,!incremental && optimum<0);
    if(incremental)oracle.build(w,n,target,cap,menu);
    auto rejects=[&](int v,int d){
        if(optimum>=0)return !tileWave->viable(v,d,cap);
        return incremental?d+oracle.lowerAt(v)>cap:proof.rejects(v,d,cap);
    };
    if(context){
        if constexpr(Request){if(rejects(root,0)){++workClock.units;return false;}}
        else if(none_of(sources.begin(),sources.end(),[&](auto e){return rejects(e.first,w.groupDepth[e.first])==false;})){
            ++workClock.units;return false;
        }
        ensure();
    }
    if(incremental && oracle.original){
        int start=root,prefix=0,best=INT_MAX;
        if constexpr(!Request)for(auto [v,p]:sources){
            int d=w.groupDepth[v],bound=d+oracle.lowerAt(v);
            if(bound<best){best=bound;start=v;prefix=d;}
        }
        // A complete descending trace supplies an upper bound. Preserve
        // the stock queue priorities and tie order in the final search.
        int v=start,cost=prefix;
        while(v!=target && cost<cap){
            int here=oracle.lowerAt(v);
            if(here<=0 || here+cost>=cap)break;
            int next=-1,stepCost=0;
            for(int j=0;j<6;++j){
                auto [u,edge]=rotatedSteps[v][rot+j];
                if(u<0 || !active->open[g.index[u]] || oracle.lowerAt(u)+edge!=here)continue;
                next=u;stepCost=edge;break;
            }
            if(next<0)break;
            if constexpr(Request){
                int m=w.a.owner[next];
                if(m>=0 && m!=n && m!=w.a.owner[v])stepCost+=1+menu->releaseCost[next]/divisor;
            }
            cost+=stepCost;v=next;
        }
        if(v==target)cap=min(cap,cost);
    }
    auto push=[&](int cell,int p,int cost,int key){
        label[cell]=base+cost;parent[cell]=p;
        int index=tickets.size();tickets.push_back({cell,head[key]});head[key]=index;
        lo=min(lo,key);hi=max(hi,key);
    };
    if constexpr(Request){
        int root=nets[n].root,c=g.index[root];
        if(h[c]<=cap && !rejects(root,0))push(c,-1,0,h[c]);
    }else for(auto [v,p]:sources){
        int c=g.index[v],d=w.groupDepth[v],key=d+h[c];
        if(guided)key=d+proof.estimate(v,h[c]);
        if(key<=cap && !rejects(v,d))push(c,-1,d,key);
    }
    const int goal=g.index[target];
    const int* dir=g.dir+rot;
    uint64_t pops=0;
    while(lo<=hi){
        if(head[lo]<0){++lo;continue;}
        auto item=tickets[head[lo]];head[lo]=item.next;
        int u=item.v;
        if(label[u]<base)continue;
        int d=label[u]-base;
        label[u]=base-1-d;++pops;
        if(u==goal){
            if constexpr(Request){
                for(int c=u;c>=0;c=parent[c])path->push_back(g.original[c]);
            }else{
                if(w.boundedCells.empty())w.boundedCells.resize(g.size);
                for(int c=u;parent[c]>=0;c=parent[c]){
                    int depth=base-1-label[c];
                    w.boundedCells[c]={0,~depth,parent[c]};
                }
            }
            workClock.units+=pops;return true;
        }
        if(pops>=expansionLimit){workClock.units+=pops;return false;}
        int owner=-1;
        if constexpr(Request)owner=w.a.owner[g.original[u]];
        unsigned bits=active->neighbors[u];
        bits=((bits>>rot)|(bits<<(6-rot)))&63u;
        const int* step=grid.steps[g.layer[u]].data()+rot;
        while(bits){
            unsigned k=__builtin_ctz(bits);bits&=bits-1;
            int v=u+dir[k],cost=d+step[k];
            if(base+cost>=label[v])continue;
            int site=g.original[v];
            if constexpr(Request){
                int m=w.a.owner[site];
                if(m>=0 && m!=n && m!=owner){
                    cost+=1+menu->releaseCost[site]/divisor;
                    if(base+cost>=label[v])continue;
                }
            }
            int key=cost+h[v];
            if(key<=cap && !rejects(site,cost)){
                if(guided || budgeted)key=cost+proof.estimate(site,h[v]);
                if(key<=cap)push(v,u,cost,key);
            }
        }
    }
    workClock.units+=pops+1;return false;
}
template bool MaskSearch::path<true>(Worker&,int,const Edges&,int,int,int,const VacancyMenu*,int,vector<int>*);
template bool MaskSearch::path<false>(Worker&,int,const Edges&,int,int,int,const VacancyMenu*,int,vector<int>*);
}
