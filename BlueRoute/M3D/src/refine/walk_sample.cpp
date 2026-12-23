// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/refine/vacancy_menu.hpp"

namespace routing {
// Replay a sampled donor on the live board. A sample is a complete legal
// tree on its original board; check each occupied site before installing it.
bool VacancyMenu::replaySample(Worker& w,int n,int slack,vector<int>& exposed)const{
    const auto& row=sampled[n];
    if(row.empty())return false;
    auto old=w.a.trees[n];
    int start=w.rnd(row.size());
    for(int j=0;j<min(3,int(row.size()));++j){
        const auto& t=row[(start+j)%row.size()];
        if(t==old || t->score>old->score+slack || t->edges==old->edges)continue;
        bool fits=true;
        for(auto [v,p]:t->edges)if(w.a.owner[v]>=0 && w.a.owner[v]!=n){fits=false;break;}
        if(!fits)continue;
        w.a.remove(n);w.a.put(n,t);
        for(auto [v,p]:old->edges)if(w.a.owner[v]<0){
            for(int u:adj[v])if(u>=0 && w.a.owner[u]>=0 && w.a.owner[u]!=n)
                exposed.push_back(w.a.owner[u]);
        }
        return true;
    }
    return false;
}
}
