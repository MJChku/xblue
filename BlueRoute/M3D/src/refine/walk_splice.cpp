// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/refine/vacancy_repair.hpp"

namespace routing {
// Replace a cut lying inside one unbranched section. All downstream sinks
// pay the same change in section length, giving an exact local budget.
Ptr spliceBlocked(Worker& w,int n,int cap,bool& handled) {
    const auto& old=w.a.trees[n];
    int first=-1,hits=0;
    for(auto [v,p]:old->edges)if(w.groupBan[v]==w.banStamp){
        if(!w.a.interior(v))return {};
        if(first<0)first=v;
        ++hits;
    }
    if(!hits){handled=true;return old->score<=cap?old:Ptr{};}
    int last=first,remaining=hits-1;
    while(remaining){
        if(!w.a.interior(last))return {};
        last=w.a.kid[last];
        if(w.groupBan[last]==w.banStamp)--remaining;
    }
    int start=w.a.parent[first],end=w.a.kid[last];
    auto extend=max(1,int(sqrt(double(W)*H))/(2*max(1,L)));
    int before=w.rnd(extend),after=w.rnd(extend);
    for(int i=0;i<before && w.a.interior(start);++i)start=w.a.parent[start];
    for(int i=0;i<after && w.a.interior(end);++i)end=w.a.kid[end];
    handled=true;
    int load=w.a.load[end],length=w.a.depth[end]-w.a.depth[start];
    if(load<=0)return {};
    int extra=cap-old->score;
    int budget=length+extra/load-(extra%load<0);
    if(budget<lower(start,end))return {};
    // Protect every retained cell from re-entry. Internal removed cells
    // stay available unless the live proposal explicitly banned them.
    ++w.edgeEpoch;
    for(int v=w.a.parent[end];v!=start;v=w.a.parent[v])w.edgeStamp[v]=w.edgeEpoch;
    for(auto [v,p]:old->edges)if(v!=end && w.edgeStamp[v]!=w.edgeEpoch)w.groupBan[v]=w.banStamp;
    w.groupDepth[start]=0;
    if(!w.boundedPath(n,{{start,-1}},end,budget,w.rnd(6)))return {};
    Edges section;
    int space=old->space;
    for(int v=end;v!=start;){
        int p=repairGrid.original[w.boundedCells[repairGrid.index[v]].parent];
        section.emplace_back(v,p);space+=spaceCost(p,v);v=p;
    }
    auto tree=make_shared<Tree>();
    tree->score=old->score+load*((~w.boundedCells[repairGrid.index[end]].cost)-length);
    tree->edges.reserve(old->edges.size()+section.size());
    for(auto [v,p]:old->edges){
        if(v==end)tree->edges.insert(tree->edges.end(),section.rbegin(),section.rend());
        if(v==end || w.edgeStamp[v]==w.edgeEpoch)space-=spaceCost(v,p);
        else tree->edges.emplace_back(v,p);
    }
    tree->space=space;
    return tree;
}
}
