// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/core/types.hpp"
#include "routing/parallel/worker.hpp"

namespace routing {

void refine(Worker &w,double limit,bool privateStart=false);

void cleanFinish(Worker &w,double limit);

} // namespace routing
