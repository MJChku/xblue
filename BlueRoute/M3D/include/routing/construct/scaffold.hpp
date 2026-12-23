// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/core/layout.hpp"
#include "routing/core/types.hpp"

namespace routing {

struct Scaffold {
 int mode=0,forecast=0;
 vector<Ptr> partial,complete,pilot;
 vector<double> rank;
 vector<int> stemOwner,stemLoad,gates;
 vector<vector<int>> gateRoutes;
 vector<int> pilotSinks,pilotDepth;
};

} // namespace routing
