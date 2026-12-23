// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/parallel/worker.hpp"
namespace routing {
// Enabled only while executing the affected-prefix warm refinement worker.
inline thread_local bool useVacancyRepair=false;
Ptr spliceBlocked(Worker& w,int n,int cap,bool& handled);
Ptr repairAffected(Worker& w,int n,int cap);
}
