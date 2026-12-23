// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/core/types.hpp"
#include "routing/core/verify.hpp"
#include "routing/parallel/incumbent.hpp"
#include "routing/parallel/worker.hpp"
#include "routing/schedule/clock.hpp"

namespace routing {

struct Snapshot {
  vector<Ptr> trees;
  int score=1000000000;
  double next=0;
  void save(const Layout &layout,bool force=false);
};

struct WorkerTimes {
  double teamWait=0,barriers=0,island=0,layer=0,search=0,explore=0,finish=0;
};

struct TeamCounters {
    WorkerTimes workTimes[16];
};
extern TeamCounters* teamCounters;

struct TeamMutex {
  mutex underlying;
  void lock(){double t=seconds();underlying.lock();teamCounters->workTimes[omp_get_thread_num()].teamWait+=seconds()-t;}
  void unlock(){underlying.unlock();}
};

struct Team {
  LeaseTable leases;
  Snapshot verified;
  TeamMutex lock;
  unique_ptr<Layout> best;
  int accepted=0, initial=0, scaffold=-1, trial=-1, atCut=0, afterMix=0;
};

inline thread_local Team *team=nullptr;

inline thread_local int role=0, teamSize=16;

void loadSnapshot(Layout &layout,const vector<Ptr> &trees);

void verifyOrRestore(Team &state);

struct Start {
  int score, scaffold, trial;
  vector<Ptr> trees;
};

void sync(Worker &w);

bool publish(Worker &w);

} // namespace routing
