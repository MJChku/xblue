// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/refine/vacancy_wishes.hpp"

namespace routing {
void VacancyWishes::probe(Worker& w,int n){
    auto& out=byBuyer[n];out.clear();
    w.rimA.resize(V);w.rimB.resize(V);
    int root=nets[n].root;
    for(int t:nets[n].sink){
        int cap=w.a.depth[t];
        if(cap<=lower(root,t))continue;
        ++w.probeStamp;
        w.traceFront(n,root,t,cap,w.rimA,w.frontierA);
        w.traceFront(n,t,root,cap,w.rimB,w.frontierB);
        vector<int> entry(N,-1);
        auto consider=[&](int u,int v,int edge){
            if(w.rimB[v].tag!=w.probeStamp)return;
            int d=w.a.owner[u];
            if(w.a.owner[v]!=d)return;
            int gain=cap-w.rimA[u].d-edge-w.rimB[v].d;
            if(gain<=0)return;
            int& i=entry[d];
            Wish wish{n,d,u,v,w.rimA[u].from,w.rimB[v].from,gain};
            if(i<0){i=out.size();out.push_back(wish);}
            else if(gain>out[i].gain || (gain==out[i].gain && !w.rnd(4)))out[i]=wish;
        };
        for(int u:w.frontierA){
            consider(u,u,0);
            for(int v:adj[u])if(v>=0)consider(u,v,delay(u,v));
        }
    }
}
void VacancyWishes::index(){
    for(auto& row:byDonor)row.clear();
    for(auto& row:byBuyer)for(auto& w:row)byDonor[w.donor].push_back(w);
}
bool VacancyWishes::donate(Worker& w,int n,int slack) const {
    const auto& requests=byDonor[n];
    if(requests.empty())return false;
    vector<pair<int,int>> rank;
    for(size_t i=0;i<requests.size();++i){
        const auto& r=requests[i];
        if(w.a.owner[r.enter]!=n || w.a.owner[r.leave]!=n)continue;
        rank.emplace_back((1+w.rnd(63))*r.gain,i);
    }
    if(rank.empty())return false;
    sort(rank.rbegin(),rank.rend());
    vector<int> bans, buyers;
    int projected=0,count=1+w.rnd(5);
    for(auto [key,i]:rank){
        const auto& r=requests[i];
        if(find(buyers.begin(),buyers.end(),r.buyer)!=buyers.end())continue;
        buyers.push_back(r.buyer);projected+=r.gain;
        bans.insert(bans.end(),{r.enter,r.leave,r.before,r.after});
        if(int(buyers.size())>=count)break;
    }
    int before=w.a.score;
    auto replace=[&](int m,const vector<int>& blocked,int cap){
        w.groupIndex[m]=0;
        auto t=w.groupRoute(m,blocked,{},cap);
        w.groupIndex[m]=-1;
        if(!t)return false;
        w.save(m);w.a.remove(m);w.a.put(m,t);return true;
    };
    if(!replace(n,bans,w.a.trees[n]->score+projected+slack))return false;
    for(int m:buyers)replace(m,{},w.a.trees[m]->score-1);
    if(w.a.score>before+slack){w.rollback();return false;}
    return true;
}
}
