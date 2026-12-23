// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/search/walk_mask.hpp"
#include "routing/refine/walk_bound.hpp"
#include "routing/refine/walk_corridor.hpp"
#include "routing/search/walk_search.hpp"
#include "routing/refine/walk_guide.hpp"
#include "routing/parallel/worker.hpp"

namespace routing {
bool Worker::boundedPath(int net,const Edges& sources,int target,int ceiling,int rotation) {
    if(maskSearch && maskSearch->active && ceiling<65535)return maskSearch->path<false>(*this,net,sources,target,ceiling,rotation,nullptr,1,nullptr);
    if(useMeetPath)return meetPath(*this,net,sources,target,ceiling,rotation,nullptr,1,nullptr);
    const auto& grid=repairGrid;
    // The old suffix to any seeded tree vertex supplies a legal upper bound.
    if(walkBounds && config.WALKFAST==7 && a.depth[target]<ceiling){
        int v=target;
        while(groupTree[v]!=treeStamp && groupBan[v]!=banStamp && a.parent[v]>=0)v=a.parent[v];
        if(groupTree[v]==treeStamp)ceiling=min(ceiling,groupDepth[v]+a.depth[target]-a.depth[v]);
    }
    if(boundedCells.empty())boundedCells.resize(grid.size);
    if(++boundedEpoch==0){boundedCells.assign(grid.size,{});boundedEpoch=1;}
    auto& head=repairWave.head;
    auto& tickets=repairWave.tickets;
    if(int(head.size())<=ceiling)head.resize(ceiling+1);
    fill_n(head.begin(),ceiling+1,-1);
    tickets.clear();
    int first=ceiling+1,highest=-1;
    auto enqueue=[&](int cell,int prev,int cost,int key){
        boundedCells[cell]={boundedEpoch,cost,prev};
        int index=tickets.size();
        tickets.push_back({cell,head[key]});head[key]=index;
        first=min(first,key);highest=max(highest,key);
    };
    const auto* corridor=walkCorridors?walkCorridors->allowed[net].data():nullptr;
    const int* bounds=atlas.origin[target];
    const uint16_t* hint=walkGuide && !walkGuide->distance[target].empty()?walkGuide->distance[target].data():nullptr;
    QueryBound proof(*this,net,target,ceiling,nullptr);
    for(auto [v,p]:sources){
        int cell=grid.index[v],cost=groupDepth[v],key=cost+(hint?hint[cell]:bounds[grid.boundIndex[cell]]);
        if(config.WALKFAST==7)key=cost+proof.estimate(v,key-cost);
        if(key<=ceiling && (config.WALKFAST==7 || !proof.rejects(v,cost,ceiling)))enqueue(cell,-1,cost,key);
    }
    const int goal=grid.index[target],*direction=grid.dir+rotation;
    const int* boundStep=grid.boundDirection+rotation;
    const int dz[12]={0,0,0,0,1,1,0,0,0,0,1,1};
    uint64_t pops=0;
    while(first<=highest){
        if(head[first]<0){++first;continue;}
        auto item=tickets[head[first]];
        head[first]=item.next;
        int u=item.v,cost=boundedCells[u].cost;
        if(cost<0)continue;
        boundedCells[u].cost=~cost;
        ++pops;
        if(u==goal){workClock.units+=pops;return true;}
        const int* h=bounds+grid.boundIndex[u];
        int step[2]={ld[grid.layer[u]],via};
        for(int i=0;i<6;++i){
            int v=u+direction[i],g=cost+step[dz[i+rotation]];
            auto& next=boundedCells[v];
            if(next.seen==boundedEpoch && g>=next.cost)continue;
            int site=grid.original[v];
            if(site<0 || (corridor && !corridor[v] && a.owner[site]!=net) || groupBan[site]==banStamp || (pin[site]>=0 && pin[site]!=net) ||
               (a.owner[site]>=0 && groupIndex[a.owner[site]]<0)){
                // A seeded cell remains an expansion source even if re-entry is blocked.
                if(next.seen!=boundedEpoch)next={boundedEpoch,-1,-1};
                continue;
            }
            int key=g+(hint?hint[v]:h[boundStep[i]]);
            if(key>ceiling)continue;
            if(config.WALKFAST==7)key=g+proof.estimate(site,key-g);
            if(key<=ceiling && (config.WALKFAST==7 || !proof.rejects(site,g,ceiling)))enqueue(v,u,g,key);
        }
    }
    workClock.units+=pops+1;
    return false;
}
} // namespace routing
