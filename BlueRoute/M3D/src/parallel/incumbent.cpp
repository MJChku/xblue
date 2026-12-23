// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/core/layout.hpp"
#include "routing/parallel/incumbent.hpp"
#include "routing/schedule/clock.hpp"
#include "routing/schedule/trace.hpp"

namespace routing {

void recordVerified(const Layout &layout){
 if(layout.score>=incumbent.score)return;

 if(layout.score<incumbent.score){
   incumbent.trees=layout.trees;incumbent.score=layout.score;
   incumbent.history.emplace_back(seconds()-runStart,layout.score);tlog(2,layout.score,0);
 }
}

} // namespace routing
