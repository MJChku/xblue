// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/moves.hpp"

namespace brx {
Patch pair(const Request &r) {
  auto a = anchor(r);
  auto near = otherRuns(r, a, 2);
  if (near.empty())
    return {};
  int other = near[r.pick % near.size()].id;
  Patch p;
  for (int id : {a.id, other}) {
    auto t = r.view.tree(id);
    if (!reroutePin(t, id, r.pick % t.pins.size(), r.pick / 3))
      return {};
    p.emplace(id, move(t));
  }
  return p;
}
} // namespace brx
