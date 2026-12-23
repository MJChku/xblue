// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/core/types.hpp"
#include "routing/parallel/worker.hpp"

namespace routing {

// Each worker walks its own complete layout. Workers donate legal improvements
// to the incumbent and periodically copy it to begin another cooling cycle.
struct AnnealCounts{
 long long proposed=0,rebuilt=0,accepted=0,up=0,upCost=0,upMax=0,down=0,equal=0,owners=0,restarts=0,settled=0;
 void add(const AnnealCounts &s){
   proposed+=s.proposed;rebuilt+=s.rebuilt;accepted+=s.accepted;up+=s.up;upCost+=s.upCost;upMax=max(upMax,s.upMax);
   down+=s.down;equal+=s.equal;owners+=s.owners;restarts+=s.restarts;settled+=s.settled;
 }
};

// Each worker walks its own complete layout. Workers donate legal improvements
// to the incumbent and periodically copy it to begin another cooling cycle.

void restoreTrees(Layout &layout,const vector<Ptr> &snapshot);

void annealPhase(Worker &w,double stop,bool keepLayer=false);

struct AnnealCounters {
    AnnealCounts allAnneal;
    long long bidTrials=0,bidWins=0,bidNet=0,corridorTrials=0,groupFits=0,leadFits=0,fieldChanges=0,fieldPorts=0;
};
extern AnnealCounters* annealCounters;

} // namespace routing
