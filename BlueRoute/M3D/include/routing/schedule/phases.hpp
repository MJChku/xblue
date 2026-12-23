// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/core/types.hpp"
#include "routing/parallel/exchange.hpp"

namespace routing {

// The low 32 bits select construction. The next 10, 11 and 11 bits
// optionally select opening, walker and continuation streams at existing handoffs.
// Each execution still builds every parent from the current case.
inline const uint64_t masterSeed=config.SEED;

void selectStream(Worker &w,int id,unsigned shift,unsigned width,bool lastCycle=false);

void integrate(Worker &w,vector<Team> &families,Team &elite,Exchange &exchange,
               int id,int threads,double construction,double processEnd,
               Exchange &branch,Exchange &otherBranch,bool twins,double joinAt);

} // namespace routing
