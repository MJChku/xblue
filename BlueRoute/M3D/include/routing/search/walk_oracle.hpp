// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/refine/walk_bound.hpp"

namespace routing {
// Incremental reverse labels for paths made possible by opened cells.
struct SuffixOracle {
    const uint16_t* original=nullptr;
    const int* rootBound=nullptr;
    struct Label {unsigned epoch=0;int cost=0;};
    vector<Label> labels;
    vector<int> head;
    vector<PackedWave::Ticket> tickets;
    unsigned epoch=0;
    int floor=INT_MAX;bool simple=false;
    void build(const Worker&,int n,int target,int cap,const VacancyMenu*);
    int lowerAt(int v)const {
        if(!original)return 0;
        int bound=original[v];
        if(simple)return bound;
        auto l=labels[v];
        if(l.epoch==epoch && l.cost<0)return ~l.cost;
        return floor==INT_MAX?bound:min(bound,floor-rootBound[atlas.offset[v]]);
    }
};
}
