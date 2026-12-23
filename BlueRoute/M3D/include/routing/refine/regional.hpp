// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/core/layout.hpp"
#include "routing/core/types.hpp"

namespace routing {

namespace region { void sweep(FILE *metrics,Layout &board,int threads,uint64_t seed,int rounds,int baseSide,int hot); }

} // namespace routing
