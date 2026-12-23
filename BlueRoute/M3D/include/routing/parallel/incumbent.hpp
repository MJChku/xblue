// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/core/layout.hpp"
#include "routing/core/types.hpp"

namespace routing {

// Validate the immutable parent-first trees independently of Layout's owner/depth caches.
// Every child must attach to a previously visited vertex of this net.
struct Incumbent {
    vector<Ptr> trees;
    int score=1000000000;
    vector<pair<double,int>> history;
};
inline thread_local Incumbent incumbent;
inline double runStart;

void recordVerified(const Layout &layout);

} // namespace routing
