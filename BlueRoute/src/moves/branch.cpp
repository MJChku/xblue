// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/moves.hpp"

namespace brx {
Patch branch(const Request &r) {
  // Straighten a branch toward its median. When that corridor is occupied,
  // shove the obstructing run one track farther in the same direction.
  auto a = anchor(r);
  const auto &t = r.view.tree(a.id);
  auto s = t.runs[a.index];
  int pref = preferredTrack(t, a.id, a.index);
  int d = pref == s.t ? (r.pick & 1 ? 1 : -1) : (pref > s.t ? 1 : -1);
  int tr = trackStep(s.L, s.t, d);
  if (!onTrack(s.L, tr))
    return {};
  vector<std::pair<RunRef, int>> shifts{{a, tr}};
  for (auto b : inWindow(r, {s.L, tr, s.a, s.b}, 0, LI[s.L].S + 2 * LI[s.L].pad)) {
    if (b.id == a.id)
      continue;
    shifts.emplace_back(b, trackStep(s.L, tr, d));
  }
  return shiftSet(r, shifts);
}
} // namespace brx
