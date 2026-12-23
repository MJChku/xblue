// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/refine/move.hpp"
#include "routing/config/config.hpp"
#include "routing/core/geometry.hpp"
#include "routing/parallel/worker.hpp"
#include "routing/schedule/clock.hpp"
#include "routing/search/cut.hpp"

namespace routing {

bool Worker::cutWindow(int anchor,int side,int axis,int clearing){
   ++cutCalls;side=gridLength(side);
   int dims[3]={W,H,L},stride[3]={1,W,WH},coord[3]={px[anchor],py[anchor],pz[anchor]};
   int len[3]={min(W,side),min(H,side),L},beg[3];
   if(clearing<0 && rnd(100)<config.LONGCUT){
     int along=rnd(2);len[along]=min(dims[along],side+gridLength(4+rnd(16)));
   }
   for(int k=0;k<3;k++)beg[k]=clamp(coord[k]-len[k]/4-rnd(max(1,len[k]/2)),0,dims[k]-len[k]);
   if(railAxis>=0){
     int a=railAxis?py[railStart]:px[railStart],b=railAxis?py[railEnd]:px[railEnd];
     int lo=max(0,min(a,b)-3),hi=min(dims[railAxis]-1,max(a,b)+3);
     beg[railAxis]=lo;len[railAxis]=hi-lo+1;
   }
   int sz=len[axis],dt=stride[axis],b=(axis+1)%3,c=(axis+2)%3;
   if(sz<2)return false;
   int origin=beg[0]+W*beg[1]+WH*beg[2];
   auto inside=[&](int v){return v>=0 && px[v]>=beg[0] && px[v]<beg[0]+len[0] &&
         py[v]>=beg[1] && py[v]<beg[1]+len[1];};
   static thread_local pmr::unsynchronized_pool_resource pool;
   pmr::monotonic_buffer_resource scratch(&pool);
   vector<CutRun> runs;
   vector<int> varChild,oldPos,count(N),heads;
   vector<pair<int,int>> less;
   auto var=[&](int child,int z){
     int &id=cutVar[child];if(id<0){id=oldPos.size();oldPos.push_back(z);varChild.push_back(child);}return id;
   };
   for(int i=0;i<len[b];i++)for(int j=0;j<len[c];j++){
     int base=origin+i*stride[b]+j*stride[c],prev=-1;
     for(int lo=0;lo<sz;){
       int v=base+lo*dt,n=a.owner[v];if(n<0){++lo;continue;}
       int hi=lo;
       while(hi+1<sz){
         int u=base+hi*dt,t=u+dt;
         if(a.owner[t]!=n || (a.parent[t]!=u && a.parent[u]!=t))break;
         ++hi;
       }
       CutRun run{n,base,lo,hi,-1,-1,-1,pmr::vector<pair<int,int>>(&scratch)};
       count[n]+=hi-lo+1;
       for(int k=lo;k<=hi;k++){
         int u=base+k*dt,p=a.parent[u];
         if(!((k>lo && p==u-dt) || (k<hi && p==u+dt))){
           run.entry=u;run.parent=p;run.input=inside(p)?var(u,k):-1-k;
         }
         if(terminal[u]==n)run.outputs.emplace_back(-1-k,1);
         for(int t:adj[u])if(t>=0 && a.owner[t]==n && a.parent[t]==u){
           if((k>lo && t==u-dt) || (k<hi && t==u+dt))continue;
           run.outputs.emplace_back(inside(t)?var(t,k):-1-k,a.load[t]);
         }
       }
       if(prev>=0)less.emplace_back(prev,runs.size());
       prev=runs.size();runs.push_back(move(run));lo=hi+1;
     }
   }
   for(int v:varChild)cutVar[v]=-1;
   if(oldPos.empty())return false;
   vector<int> lowerBound(oldPos.size(),0),upperBound(oldPos.size(),sz-1),position=oldPos;
   for(auto &g:runs)if(count[g.net]==(int)a.trees[g.net]->edges.size()){
     auto freeze=[&](int v){if(v>=0)lowerBound[v]=upperBound[v]=oldPos[v];};
     freeze(g.input);for(auto [v,w]:g.outputs)freeze(v);
   }
   pmr::vector<pmr::vector<int>> ports(&scratch);ports.resize(runs.size());
   for(size_t i=0;i<runs.size();i++){
     auto &p=ports[i];p.push_back(runs[i].input);
     for(auto [t,w]:runs[i].outputs)if(find(p.begin(),p.end(),t)==p.end())p.push_back(t);
   }
   if(clearing>=0){
     for(size_t i=0;i<runs.size();i++){
       auto &r=runs[i];int gapStart=0,best=100000000,bestLo=0,bestHi=-1;
       for(int k=0;k<=sz;k++){
         if(k<sz && locked[r.base+k*dt]!=lseq && pin[r.base+k*dt]!=clearing)continue;
         if(gapStart<k){
           bool feasible=true;int score=0;
           for(int t:ports[i]){
             if(t<0){if(-1-t<gapStart || -1-t>=k)feasible=false;continue;}
             if(upperBound[t]<gapStart || lowerBound[t]>=k)feasible=false;
             score+=abs(oldPos[t]-clamp(oldPos[t],gapStart,k-1));
           }
           score=score*8+rnd(8);
           if(feasible && score<best){best=score;bestLo=gapStart;bestHi=k-1;}
         }
         gapStart=k+1;
       }
       if(bestHi<bestLo)return false;
       for(int t:ports[i])if(t>=0){lowerBound[t]=max(lowerBound[t],bestLo);upperBound[t]=min(upperBound[t],bestHi);}
     }
   }
   auto at=[](int id,const vector<int>&pos){return id<0?-1-id:pos[id];};
   constexpr int impossible=100000000;
   auto optimize=[&](const vector<pair<int,int>>&constraints){
   auto low=lowerBound,high=upperBound;
   vector<pair<int,int>> order;
   for(auto [i,j]:constraints)for(int u:ports[i])for(int v:ports[j]){
     if(u<0 && v>=0)low[v]=max(low[v],-u);
     else if(v<0 && u>=0)high[u]=min(high[u],-2-v);
     else if(u>=0 && v>=0)order.emplace_back(u,v);
     else if(-1-u>=-1-v)return impossible;
   }
   bool changed=true;
   for(int pass=0;changed;pass++){
     if(pass>sz)return impossible;
     changed=false;
     for(auto [u,v]:order){
       if(low[v]<=low[u]){low[v]=low[u]+1;changed=true;}
       if(high[u]>=high[v]){high[u]=high[v]-1;changed=true;}
       if(low[v]>high[v] || low[u]>high[u])return impossible;
     }
   }
   int num=2;
   vector<int> start(oldPos.size());
   for(size_t i=0;i<oldPos.size();i++){if(high[i]<low[i])return impossible;start[i]=num;num+=high[i]-low[i];}
   CutGraph g(num);int inf=100000000;
   auto node=[&](int v,int k){
     if(v<0)return k<=-1-v?0:1;
     if(k<=low[v])return 0;if(k>high[v])return 1;
     return start[v]+k-low[v]-1;
   };
   for(int v=0;v<(int)oldPos.size();v++){
     for(int k=low[v]+1;k<=high[v];k++){
       int t=node(v,k);
       if(k>low[v]+1)g.edge(t,t-1,inf);
       if(axis==2){
         int d=a.load[varChild[v]]*(ld[k]-ld[k-1]);
         if(d>0)g.edge(t,1,d);else if(d<0)g.edge(0,t,-d);
       }
     }
   }
   for(auto [u,v]:order)for(int k=low[u]+1;k<=high[u];k++)
     g.edge(node(u,k),node(v,k+1),inf);
   for(auto &r:runs){
     int cost=axis==2?via:ld[pz[r.base]];
     for(auto [v,weight]:r.outputs)if(weight && v!=r.input){
       int lo=min(v<0?-1-v:low[v],r.input<0?-1-r.input:low[r.input]);
       int hi=max(v<0?-1-v:high[v],r.input<0?-1-r.input:high[r.input]);
       for(int k=lo+1;k<=hi;k++){
         int s=node(r.input,k),t=node(v,k);
         if(s==t || (s<2 && t<2))continue;
         g.edge(s,t,weight*cost,weight*cost);
       }
     }
   }
   g.solve();
   int delta=0;
   for(int i=0;i<(int)oldPos.size();i++){
     int pos=low[i];
     while(pos<high[i] && g.level[node(i,pos+1)]>=0)++pos;
     position[i]=pos;
     if(axis==2)delta+=(ld[pos]-ld[oldPos[i]])*a.load[varChild[i]];
   }
   for(auto &r:runs){
     int op=at(r.input,oldPos),np=at(r.input,position);
     int cost=axis==2?via:ld[pz[r.base]];
     for(auto [v,w]:r.outputs)delta+=cost*w*(abs(at(v,position)-np)-abs(at(v,oldPos)-op));
   }
   return delta;
   };
   int delta=optimize(less);
   if(clearing<0 && rnd(100)<config.FLIP){
     int critical=a.owner[anchor],budget=config.FLIPNODES;
     vector<int> best=position;
     vector<pair<int,int>> constraints;
     for(int i=0,last=-1;i<(int)runs.size();i++){
       if(!i || runs[i].base!=runs[i-1].base)last=-1;
       if(runs[i].net==critical)continue;
       if(last>=0)constraints.emplace_back(last,i);
       last=i;
     }
     auto explore=[&](auto&&self)->void{
       if(--budget<0)return;
       int bound=optimize(constraints);if(bound>=delta)return;
       vector<pair<int,int>> clashes;
       for(int i=0;i<(int)runs.size();i++)if(runs[i].net==critical){
         int lo=sz,hi=-1;
         for(int p:ports[i]){int pos=at(p,position);lo=min(lo,pos);hi=max(hi,pos);}
         int first=i;while(first>0 && runs[first-1].base==runs[i].base)--first;
         for(int j=first;j<(int)runs.size() && runs[j].base==runs[i].base;j++)if(j!=i){
           int low=sz,high=-1;
           for(int p:ports[j]){int pos=at(p,position);low=min(low,pos);high=max(high,pos);}
           if(low<=hi && lo<=high){
             if(lo+hi<low+high || (lo+hi==low+high && i<j))clashes.emplace_back(i,j);
             else clashes.emplace_back(j,i);
           }
         }
       }
       if(clashes.empty()){delta=bound;best=position;return;}
       size_t keep=constraints.size();
       if(clashes.size()>2 && budget>3){
         constraints.insert(constraints.end(),clashes.begin(),clashes.end());
         self(self);constraints.resize(keep);
       }
       auto [i,j]=clashes[rnd(clashes.size())];
       for(int k=0;k<2;k++){
         constraints.emplace_back(i,j);self(self);constraints.resize(keep);swap(i,j);
       }
     };
     explore(explore);position=move(best);
   }
   if(delta>=impossible || (clearing<0 && delta>=0))return false;
   vector<Edges> pieces;vector<int> owners;
   for(auto &r:runs){
     int input=at(r.input,position),lo=input,hi=input;
     bool changed=input!=at(r.input,oldPos);
     for(auto [v,w]:r.outputs){
       int p=at(v,position);lo=min(lo,p);hi=max(hi,p);changed|=p!=at(v,oldPos);
     }
     if(!changed)continue;
     int id=pieces.size(),entry=r.base+input*dt;
     for(int k=r.lo;k<=r.hi;k++)segmentId[r.base+k*dt]=id;
     Edges e{{entry,r.input<0?r.parent:entry+(r.parent-r.entry)}};
     for(int k=input-1;k>=lo;k--)e.emplace_back(r.base+k*dt,r.base+(k+1)*dt);
     for(int k=input+1;k<=hi;k++)e.emplace_back(r.base+k*dt,r.base+(k-1)*dt);
     pieces.push_back(move(e));heads.push_back(r.entry);
     if(find(owners.begin(),owners.end(),r.net)==owners.end())owners.push_back(r.net);
   }
   vector<Edges> trees;
   for(int n:owners){
     Edges e;
     for(auto [v,p]:a.trees[n]->edges){
       int id=segmentId[v];if(id<0)e.emplace_back(v,p);
       else if(v==heads[id])e.insert(e.end(),pieces[id].begin(),pieces[id].end());
       segmentId[v]=-1;
     }
     trees.push_back(move(e));
   }
   if(!validPatch(owners,trees,delta))return false;
   int before=a.score;
   for(int n:owners){save(n);a.remove(n);}
   for(size_t i=0;i<owners.size();i++)replace(owners[i],move(trees[i]));
   if(a.score!=before+delta)abort();
   ++cutWins;cutGain-=delta;return true;
 }

const Move moves::cut{[](Worker& w, const MoveTarget& t) {
    return w.cutWindow(w.pickAnchor(t.net,t.vertex,8), config.CUTSIDE+w.rnd(config.CUTSPAN), w.rnd(3));
}};

} // namespace routing
