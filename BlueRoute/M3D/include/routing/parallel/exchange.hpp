// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/core/types.hpp"
#include "routing/parallel/team.hpp"

namespace routing {

// Each slot has one writer. Copy immutable trees while holding the slot lock,
// then do all route construction and scoring outside it.
struct Landing {
  mutex lock;
  vector<Ptr> trees;
  int cycle=-1;
};

struct Measurements {
  int crosses=0, children=0, wins=0, gain=0, maxDistance=0, anchorWins=0,anchorGain=0;
};

void offer(Team &group,const vector<Ptr> &trees);

// A row has one writer until the first barrier. The single reduction reads all
// rows in logical worker order. Readers consume its immutable result before
// the next reduction. Private team caches and leases never cross threads.
using Forest = vector<Ptr>;

struct ExchangeRow {
  Forest family, elite, champion;
};

struct Exchange {
  array<ExchangeRow,16> row;
  vector<Forest> family;
  Forest elite,champion,atEleven;
  vector<pair<double,int>> history;
  explicit Exchange(int k):family(k){}
  static void choose(Forest &best,const Forest &candidate){
    if(!candidate.empty() && (best.empty() || treeTotal(candidate)<treeTotal(best)))best=candidate;
  }
  static void blend(Forest &best,const Forest &candidate);
  // Each group merges its own candidates. Different groups have disjoint
  // outputs, so these reductions can run in parallel.
  void share(vector<Team>&groups,Team &local,int id,int threads,double at,bool pool);
  static void install(Team &t,const Forest &f){
    if(t.best && t.best->trees==f)return;
    if(!t.best)t.best=make_unique<Layout>();
    loadSnapshot(*t.best,f);t.verified.trees=f;t.verified.score=t.best->score;
  }
};

struct ExchangeData {
    array<Landing,16> landed;
    array<Measurements,16> measured;
    array<double,16> constructionEnd{};
};
extern ExchangeData* exchangeData;

} // namespace routing
