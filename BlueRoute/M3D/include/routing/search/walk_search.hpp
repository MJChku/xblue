// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/parallel/worker.hpp"

namespace routing {
struct VacancyMenu;
// Pass an empty source list only for a vacancy request starting at the root.
bool meetPath(Worker& w,int n,const Edges& sources,int target,int cap,int rotation,
              const VacancyMenu* menu,int divisor,vector<int>* path);
inline thread_local bool useMeetPath=false;
}
