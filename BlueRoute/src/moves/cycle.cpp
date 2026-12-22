// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/moves.hpp"

namespace brx {
Patch cycle(const Request &r) {
  // Follow each run's preferred occupied track. Only a closed dependency
  // chain admits a rotation without claiming a spare track.
  auto first = anchor(r), current = first;
  vector<std::pair<RunRef, int>> path;
  set<int> seen;
  while (path.size() < 6 && seen.insert(current.id).second) {
    const auto &t = r.view.tree(current.id);
    auto s = t.runs[current.index];
    int target = preferredTrack(t, current.id, current.index);
    if (target == s.t)
      return {};
    auto hits = inWindow(r, {s.L, target, s.a, s.b}, 0, 0);
    if (hits.size() != 1)
      return {};
    path.emplace_back(current, target);
    current = hits.front();
    if (current.id == first.id && current.index == first.index && path.size() >= 3)
      return shiftSet(r, path);
  }
  return {};
}
} // namespace brx
