// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/search/walk_mask.hpp"
#include "routing/refine/walk_bound.hpp"
#include "routing/refine/walk_corridor.hpp"
#include "routing/search/walk_search.hpp"
#include "routing/refine/walk_guide.hpp"
#include "routing/refine/vacancy_menu.hpp"

namespace routing {
void VacancyMenu::sample(Worker& w) {
    fill(releaseCost.begin(),releaseCost.end(),INT_MAX);
    owner=w.a.owner;
    for(int n=0;n<N;++n)sampleNet(w,n,4);
}

void VacancyMenu::sampleNet(Worker& w,int n,int tries) {
        sampleOnReference=walkBounds && (config.WALKFAST==7 || config.WALKFAST==10 || config.WALKFAST==12 || config.WALKFAST==13 || config.WALKFAST==14);
        const auto& old=w.a.trees[n];
        bool keepSamples=config.VACANCYWALK==6 || (config.VACANCYWALK==12 && config.WALKFAST==5);
        if(keepSamples)sampled[n].clear();
        w.groupIndex[n]=0;
        for(int i=0;i<tries;++i){
            int v=old->edges[w.rnd(old->edges.size())].first;
            if(pin[v]>=0)continue;
            auto other=w.groupRoute(n,{v},{},old->score+50);
            if(!other)continue;
            if(keepSamples && other!=old)sampled[n].push_back(other);
            int cost=max(0,other->score-old->score);
            ++w.edgeEpoch;
            for(auto [u,p]:other->edges)w.edgeStamp[u]=w.edgeEpoch;
            for(auto [u,p]:old->edges)if(w.edgeStamp[u]!=w.edgeEpoch)
                releaseCost[u]=min(releaseCost[u],cost);
        }
        w.groupIndex[n]=-1;
        sampleOnReference=false;
}

bool VacancyMenu::findPath(Worker& w,int n,vector<int>& path,int& saving) const {
    const auto& net=nets[n];
    int root=net.root,sink=-1,rank=0;
    for(int t:net.sink){
        int priority=(w.a.depth[t]-lower(root,t))*(1+w.rnd(12));
        if(priority>rank){rank=priority;sink=t;}
    }
    if(sink<0)return false;
    int limit=w.a.depth[sink],rot=w.rnd(6), divisor=1+w.rnd(8);
    if(maskSearch && limit<=65535){
        MaskScope mask(w,n,this,{},{});
        if(!maskSearch->path<true>(w,n,{},sink,limit-1,rot,this,divisor,&path))return false;
        int length=0;
        for(size_t i=1;i<path.size();++i)length+=delay(path[i],path[i-1]);
        saving=limit-length;
        return true;
    }
    if(useMeetPath){
        if(!meetPath(w,n,{},sink,limit-1,rot,this,divisor,&path))return false;
        int length=0;
        for(size_t i=1;i<path.size();++i)length+=delay(path[i],path[i-1]);
        saving=limit-length;
        return true;
    }
    const uint16_t* hint=walkGuide && !walkGuide->distance[sink].empty()?walkGuide->distance[sink].data():nullptr;
    const auto* corridor=walkCorridors?walkCorridors->allowed[n].data():nullptr;
    QueryBound proof(w,n,sink,limit-1,this);
    if(proof.rejects(root,0,limit-1))return false;
    auto& q=w.q;q.reset();q.push(root,-1,0,lower(root,sink));
    int u;
    while((u=q.pop())>=0 && u!=sink){
        for(auto step=rotatedSteps[u].begin()+rot;step!=rotatedSteps[u].begin()+rot+6;++step){
            int v=step->to;
            if(v<0 || q.closed[v]==q.epoch || (pin[v]>=0 && pin[v]!=n))continue;
            int m=w.a.owner[v],g=q.d[u]+step->cost;
            if(corridor && m!=n && !corridor[repairGrid.index[v]])continue;
            if(m>=0 && m!=n){
                if(m!=owner[v] || releaseCost[v]==INT_MAX)continue;
                if(w.a.owner[u]!=m)g+=1+releaseCost[v]/divisor;
            }
            int h=hint?hint[repairGrid.index[v]]:lower(v,sink);
            if(g+h>=limit)continue;
            if(config.WALKFAST==7){
                h=proof.estimate(v,h);
                if(g+h<limit)q.push(v,u,g,h);
            }else if(!proof.rejects(v,g,limit-1))q.push(v,u,g,h);
        }
    }
    if(u!=sink)return false;
    int length=0;
    for(int v=u;v>=0;v=q.par[v]){
        path.push_back(v);
        if(q.par[v]>=0)length+=delay(v,q.par[v]);
    }
    saving=limit-length;
    return true;
}

namespace {
vector<int> pathOwners(const Worker& w,int n,const vector<int>& path) {
    vector<int> ids{n};
    for(int v:path){
        int m=w.a.owner[v];
        if(m>=0 && find(ids.begin(),ids.end(),m)==ids.end())ids.push_back(m);
    }
    return ids;
}
}

bool VacancyMenu::exchange(Worker& w,int n,int slack) const {
    vector<int> path;
    int saving=0;
    if(requests.empty()){
        if(!findPath(w,n,path,saving))return false;
    }else{
        const auto& choices=requests[n];
        if(choices.empty())return false;
        const auto& chosen=choices[w.rnd(choices.size())];
        saving=w.a.depth[chosen.path.front()]-chosen.length;
        if(saving<=0)return false;
        path=chosen.path;
    }
    auto ids=pathOwners(w,n,path);
    if(ids.size()>Worker::GroupRoutes{}.size())return false;
    shuffle(ids.begin()+1,ids.end(),w.rng);
    for(size_t i=0;i<ids.size();++i)w.groupIndex[ids[i]]=i;
    Worker::GroupRoutes fixed{};
    bool fit=false;
    int passes=config.VACANCYWALK>=3 && ids.size()>1?2:1;
    bool donorFirst=passes==2 && w.rnd(2);
    for(int pass=0;pass<passes && !fit;++pass){
        fixed={};
        int credit=slack;
        fit=true;
        for(size_t j=0;j<ids.size();++j){
            size_t i=donorFirst?(j+1)%ids.size():j;
            int m=ids[i],old=w.a.trees[m]->score;
            int cap=old+credit;
            if(!donorFirst && i==0)cap=old-1;
            if(donorFirst && i!=0)cap+=saving;
            if(donorFirst && i!=0)fixed[i]=w.groupRoute(m,path,fixed,cap);
            else fixed[i]=w.groupRoute(m,{},fixed,cap);
            if(!fixed[i]){fit=false;break;}
            credit+=old-fixed[i]->score;
        }
        donorFirst=!donorFirst;
    }
    for(int m:ids)w.groupIndex[m]=-1;
    if(!fit)return false;
    for(int m:ids){w.save(m);w.a.remove(m);}
    for(size_t i=0;i<ids.size();++i)w.a.put(ids[i],fixed[i]);
    return true;
}
}

namespace routing {
// With a frozen board, an optimistic search can be reused by all workers.
// Every install below re-reads the live blockers and prices their actual repairs.
void VacancyMenu::prepareOffers(Worker& w,int n) {
    requestOnReference=walkBounds && config.WALKFAST>=7;
    if(walkBounds)walkBounds->updateRequests(w.a,n,*this);
    auto& row=offers[n]; row.clear();
    if(!requests.empty())requests[n].clear();
    int probes=requests.empty()?12:max(2,int(sqrt(double(L)*2)));
    for(int i=0;i<probes;++i){
        vector<int> path;
        int saving=0;
        if(!findPath(w,n,path,saving))continue;
        auto ids=pathOwners(w,n,path);
        if(ids.size()>Worker::GroupRoutes{}.size())continue;
        if(!requests.empty())requests[n].push_back({path,w.a.depth[path.front()]-saving});
        for(int m:ids)w.groupIndex[m]=0;
        auto lead=w.groupRoute(n,{}, {},w.a.trees[n]->score-1);
        for(int m:ids)w.groupIndex[m]=-1;
        if(!lead)continue;
        if(none_of(row.begin(),row.end(),[&](const Offer& o){return o.tree->edges==lead->edges;}))
            row.push_back({lead,move(path),saving});
    }
    requestOnReference=false;
    if(config.VACANCYWALK==6){
        auto& alternatives=responses[n];alternatives.clear();
        for(auto& o:row){
            vector<int> ids{n};
            for(auto [v,p]:o.tree->edges){
                int m=w.a.owner[v];
                if(m>=0 && find(ids.begin(),ids.end(),m)==ids.end())ids.push_back(m);
            }
            if(ids.size()>Worker::GroupRoutes{}.size())continue;
            for(int m:ids)w.groupIndex[m]=0;
            Worker::GroupRoutes fixed{};fixed[0]=o.tree;
            shuffle(ids.begin()+1,ids.end(),w.rng);
            for(size_t j=1;j<ids.size();++j){
                int m=ids[j];
                auto alt=w.groupRoute(m,{},fixed,w.a.trees[m]->score+o.saving+16);
                if(alt){fixed[j]=alt;alternatives.emplace_back(m,alt);}
            }
            for(int m:ids)w.groupIndex[m]=-1;
        }
    }
}

bool VacancyMenu::cachedExchange(Worker& w,int n,int slack) const {
    const auto& row=offers[n];
    if(row.empty())return false;
    const int offset=w.rnd(row.size());
    for(int k=0;k<min(3,int(row.size()));++k){
        const auto& offer=row[(offset+k)%row.size()];
        int credit=w.a.trees[n]->score-offer.tree->score+slack;
        if(credit<=slack)continue;
        vector<int> ids{n};
        for(auto [v,p]:offer.tree->edges){
            int m=w.a.owner[v];
            if(m>=0 && find(ids.begin(),ids.end(),m)==ids.end())ids.push_back(m);
        }
        Worker::GroupRoutes fixed{};
        if(ids.size()>fixed.size())continue;
        if(ids.size()>2)shuffle(ids.begin()+1,ids.end(),w.rng);
        for(int m:ids)w.groupIndex[m]=0;
        fixed[0]=offer.tree;
        bool fit=true;
        for(size_t i=1;i<ids.size();++i){
            int m=ids[i],old=w.a.trees[m]->score;
            fixed[i]=w.groupRoute(m,{},fixed,old+credit);
            if(!fixed[i]){fit=false;break;}
            credit+=old-fixed[i]->score;
        }
        for(int m:ids)w.groupIndex[m]=-1;
        if(!fit)continue;
        for(int m:ids){w.save(m);w.a.remove(m);}
        for(size_t i=0;i<ids.size();++i)w.a.put(ids[i],fixed[i]);
        return true;
    }
    return false;
}
}

namespace routing {
void VacancyMenu::indexClaims(const Layout& base){
    for(auto& row:claims)row.clear();
    vector<int> seen(N,-1);
    int tick=0;
    for(int n=0;n<N;++n){
        for(size_t i=0;i<offers[n].size();++i){
            ++tick;
            for(auto [v,p]:offers[n][i].tree->edges){
                int m=base.owner[v];
                if(m>=0 && m!=n && seen[m]!=tick){
                    seen[m]=tick;claims[m].push_back({n,int(i)});
                }
            }
        }
    }
}

bool VacancyMenu::assist(Worker& w,int n,int slack) const {
    const auto& row=claims[n];
    if(row.empty())return false;
    vector<int> bans,buyers;
    int visits=min(int(row.size()),1+w.rnd(4));
    int allowance=slack;
    for(int j=0;j<visits;++j){
        auto claim=row[w.rnd(row.size())];
        int m=claim.net;
        if(find(buyers.begin(),buyers.end(),m)!=buyers.end())continue;
        auto& offer=offers[m][claim.option];
        int gain=w.a.trees[m]->score-offer.tree->score;
        if(gain<=0)continue;
        size_t before=bans.size();
        for(auto [v,p]:offer.tree->edges)if(w.a.owner[v]==n)bans.push_back(v);
        if(bans.size()==before)continue;
        buyers.push_back(m);allowance+=gain;
    }
    if(bans.empty())return false;
    int before=w.a.score;
    w.groupIndex[n]=0;
    auto donor=w.groupRoute(n,bans,{},w.a.trees[n]->score+allowance);
    w.groupIndex[n]=-1;
    if(!donor)return false;
    w.save(n);w.a.remove(n);w.a.put(n,donor);
    // Any other shortcut which this donor also opened is eligible. One
    // change can pay for itself with several independently shorter trees.
    for(auto [m,i]:row){
        if(buyers.size()>=8)break;
        if(find(buyers.begin(),buyers.end(),m)!=buyers.end())continue;
        auto& candidate=offers[m][i].tree;
        if(candidate->score>=w.a.trees[m]->score)continue;
        for(auto [v,p]:candidate->edges)if(owner[v]==n && w.a.owner[v]<0){
            buyers.push_back(m);break;
        }
    }
    buyers.push_back(n);
    for(int m:buyers){
        w.groupIndex[m]=0;
        auto t=w.groupRoute(m,{}, {},w.a.trees[m]->score-1);
        w.groupIndex[m]=-1;
        if(t){w.save(m);w.a.remove(m);w.a.put(m,t);}
    }
    if(w.a.score>before+slack){w.rollback();return false;}
    return true;
}
}

namespace routing {
bool VacancyMenu::assistCompatible(Worker& w,int n,int slack) const {
    const auto& requests=claims[n];
    if(requests.empty())return false;
    vector<pair<int,Claim>> ranked;
    int first=w.rnd(requests.size());
    for(int k=0;k<min(12,int(requests.size()));++k){
        Claim claim=requests[(first+k)%requests.size()];
        auto& tree=offers[claim.net][claim.option].tree;
        int gain=w.a.trees[claim.net]->score-tree->score;
        if(gain<=0)continue;
        bool needs=false;int other=-1,count=0;
        for(auto [v,p]:tree->edges){
            int m=w.a.owner[v];
            if(m==n)needs=true;
            else if(m>=0 && m!=claim.net && m!=other){other=m;++count;}
        }
        if(needs)ranked.push_back({gain*(3+w.rnd(24))/(1+3*count),claim});
    }
    if(ranked.empty())return false;
    stable_sort(ranked.begin(),ranked.end(),[](auto& a,auto& b){return a.first>b.first;});
    vector<Claim> chosen;vector<int> bans;
    int allowance=slack,limit=1+w.rnd(4);
    bool reserve=w.rnd(3)!=0;
    ++w.edgeEpoch;
    for(auto [rank,claim]:ranked){
        auto& tree=offers[claim.net][claim.option].tree;
        if(any_of(tree->edges.begin(),tree->edges.end(),[&](auto e){return w.edgeStamp[e.first]==w.edgeEpoch;}))
            continue;
        chosen.push_back(claim);allowance+=w.a.trees[claim.net]->score-tree->score;
        for(auto [v,p]:tree->edges){
            w.edgeStamp[v]=w.edgeEpoch;
            if(reserve || w.a.owner[v]==n)bans.push_back(v);
        }
        if(int(chosen.size())>=limit)break;
    }
    int before=w.a.score;
    auto stage=[&](int m,Ptr t){w.save(m);w.a.remove(m);w.a.put(m,t);};
    w.groupIndex[n]=0;
    auto donor=w.groupRoute(n,bans,{},w.a.trees[n]->score+allowance);
    w.groupIndex[n]=-1;
    if(!donor)return false;
    stage(n,donor);
    for(auto claim:chosen){
        int m=claim.net;auto& t=offers[m][claim.option].tree;
        if(all_of(t->edges.begin(),t->edges.end(),[&](auto e){
            int o=w.a.owner[e.first];return o<0 || o==m;
        }))stage(m,t);
        else{
            w.groupIndex[m]=0;
            auto other=w.groupRoute(m,{}, {},w.a.trees[m]->score-1);
            w.groupIndex[m]=-1;
            if(other)stage(m,other);
        }
    }
    w.groupIndex[n]=0;
    auto relaxed=w.groupRoute(n,{}, {},w.a.trees[n]->score-1);
    w.groupIndex[n]=-1;
    if(relaxed)stage(n,relaxed);
    if(w.a.score>before+slack){w.rollback();return false;}
    return true;
}
}
