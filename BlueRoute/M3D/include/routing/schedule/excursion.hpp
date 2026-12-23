// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/core/types.hpp"

namespace routing {

// Each hot walker keeps its own board until the quench finishes. Only verified
// improvements and compatible subtrees are offered to the shared incumbent.
struct ExcursionTrace {
  int cycle,worker,start,peak,hotEnd,finish,low,globalEnd;
  array<int,5> kept{};
};

struct ExcursionData {
    vector<ExcursionTrace> excursionLog;
};
extern ExcursionData* excursionData;

} // namespace routing
