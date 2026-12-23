// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/search/walk_mask.hpp"
#include "routing/refine/vacancy_repair.hpp"

namespace routing {
// Bans already describe this proposal. Retained prefixes are legal sources
// with measured physical depths, and cannot be reentered during a search.
Ptr repairAffected(Worker& w,int n,int cap) {
    if(config.WALKFAST==3){
        bool handled=false;
        auto result=spliceBlocked(w,n,cap,handled);
        if(handled)return result;
    }
    auto tree=make_shared<Tree>();
    const auto& old=w.a.trees[n];
    if(w.groupBan[nets[n].root]==w.banStamp)return {};
    ++w.treeStamp;
    for(auto [v,p]:old->edges){
        if(w.groupBan[v]==w.banStamp || (p>=0 && w.groupTree[p]!=w.treeStamp))continue;
        w.groupTree[v]=w.treeStamp;w.groupDepth[v]=w.a.depth[v];
        tree->edges.emplace_back(v,p);
    }
    if(tree->edges.size()==old->edges.size())return old->score<=cap?old:Ptr{};
    vector<int> missing;
    int floor=0;
    for(int t:nets[n].sink){
        if(w.groupTree[t]==w.treeStamp)tree->score+=w.groupDepth[t];
        else{missing.push_back(t);floor+=lower(nets[n].root,t);}
    }
    if(tree->score+floor>cap)return {};
    // Each seed remains expandable in boundedPath, including when banned.
    for(auto [v,p]:tree->edges){w.groupBan[v]=w.banStamp;if(maskSearch)maskSearch->set(v,false);}
    shuffle(missing.begin(),missing.end(),w.rng);
    for(int t:missing){
        floor-=lower(nets[n].root,t);
        if(w.groupTree[t]!=w.treeStamp){
            if(w.groupBan[t]==w.banStamp)return {};
            if(!w.boundedPath(n,tree->edges,t,cap-tree->score-floor,w.rnd(6)))return {};
            size_t first=tree->edges.size();
            for(int v=t;w.groupTree[v]!=w.treeStamp;){
                auto cell=w.boundedCells[repairGrid.index[v]];
                int p=repairGrid.original[cell.parent];
                w.groupDepth[v]=~cell.cost;w.groupTree[v]=w.treeStamp;w.groupBan[v]=w.banStamp;
                if(maskSearch)maskSearch->set(v,false);
                tree->edges.emplace_back(v,p);v=p;
            }
            reverse(tree->edges.begin()+first,tree->edges.end());
        }
        tree->score+=w.groupDepth[t];
        if(tree->score+floor>cap)return {};
    }
    ++w.lseq;
    for(int t:nets[n].sink)w.locked[t]=w.lseq;
    for(auto it=tree->edges.rbegin();it!=tree->edges.rend();++it){
        auto [v,p]=*it;
        if(p>=0 && w.locked[v]==w.lseq)w.locked[p]=w.lseq;
    }
    tree->edges.erase(remove_if(tree->edges.begin(),tree->edges.end(),[&](auto e){
        if(w.locked[e.first]!=w.lseq && e.second>=0)return true;
        if(e.second>=0)tree->space+=spaceCost(e.first,e.second);
        return false;
    }),tree->edges.end());
    return tree;
}
}
