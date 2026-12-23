// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/core/geometry.hpp"
#include "routing/core/layout.hpp"

namespace routing {

int treeTotal(const vector<Ptr> &trees){
  int total=0;for(auto &t:trees)total+=t->score;return total;
}

} // namespace routing
