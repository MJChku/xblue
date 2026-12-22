// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/moves.hpp"

namespace brx {
Patch group(const Request &r) {
  // Resolve a preference conflict jointly by pushing a small contiguous
  // chain of blocking trunks toward the first available parallel track.
  RunRef current = anchor(r);
  const auto &orig = r.view.tree(r.id);
  int pref = preferredTrack(orig, r.id, current.index);
  int direction = pref == orig.runs[current.index].t ? (r.pick & 1 ? 1 : -1)
                                                     : (pref > orig.runs[current.index].t ? 1 : -1);
  vector<std::pair<RunRef, int>> chain;
  set<int> owners;
  while (owners.insert(current.id).second && chain.size() < 5) {
    auto s = r.view.tree(current.id).runs[current.index];
    int target = trackStep(s.L, s.t, direction);
    if (!onTrack(s.L, target))
      break;
    chain.emplace_back(current, target);
    auto hits = inWindow(r, {s.L, target, s.a, s.b}, 0, LI[s.L].S);
    if (hits.empty())
      return chain.size() > 1 ? shiftSet(r, chain) : Patch{};
    if (hits.size() != 1)
      break;
    current = hits.front();
  }
  return {};
}
} // namespace brx
