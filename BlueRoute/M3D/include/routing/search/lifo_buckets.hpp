// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/core/types.hpp"

namespace routing {
// Search priorities are integral. Reuse each priority's stack across searches,
// including its capacity. A reset only discards tickets in the live key range.
struct LifoBuckets {
    vector<vector<int>> stacks;
    int low=INT_MAX, high=-1;
    void reset(int bound){
        for(int k=low;k<=high;++k)stacks[k].clear();
        if(int(stacks.size())<=bound)stacks.resize(bound+1);
        low=INT_MAX;high=-1;
    }
    void push(int cell,int key){
        if(key>=int(stacks.size()))stacks.resize(max(key+1,int(stacks.size())*2));
        stacks[key].push_back(cell);
        low=min(low,key);high=max(high,key);
    }
    int pop(){
        while(low<=high && stacks[low].empty())++low;
        if(low>high)return -1;
        auto& bucket=stacks[low];
        int v=bucket.back();bucket.pop_back();return v;
    }
};
} // namespace routing
