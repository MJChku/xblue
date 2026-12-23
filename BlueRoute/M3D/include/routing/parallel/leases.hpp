// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/core/layout.hpp"
#include "routing/core/types.hpp"

namespace routing {

// Concurrent groups reserve their old and proposed wire vertices on every worker.
struct LeaseTable {
 mutex lock;
 vector<int> vertices=vector<int>(V,-1);
};

inline thread_local LeaseTable *activeLeases=nullptr;

struct GroupLease {
 int worker;
 vector<int> held;
 explicit GroupLease(int id):worker(id){}
 bool include(const Edges &edges){
   lock_guard guard(activeLeases->lock);
   for(auto [v,p]:edges)if(activeLeases->vertices[v]>=0 && activeLeases->vertices[v]!=worker)return false;
   for(auto [v,p]:edges)if(activeLeases->vertices[v]<0){activeLeases->vertices[v]=worker;held.push_back(v);}
   return true;
 }
 ~GroupLease(){
   lock_guard guard(activeLeases->lock);
   for(int v:held)activeLeases->vertices[v]=-1;
 }
};

struct GroupCounters {
    atomic<int> groupTrials{0},groupWins{0},groupGain{0},groupNodes{0},groupSplits{0},groupSequential{0};
};
extern GroupCounters* groupCounters;

} // namespace routing
