// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/moves.hpp"

namespace brx {
Patch bundle(const Request &r) {
  // Translate adjacent parallel runs by one common offset. Preserve the
  // crossing order and require positive longitudinal overlap.
  auto a = anchor(r);
  auto s = r.view.tree(a.id).runs[a.index];
  int d = r.pick & 1 ? 1 : -1;
  vector<std::pair<RunRef, int>> shifts{{a, trackStep(s.L, s.t, d)}};
  int lo = s.a, hi = s.b;
  set<int> owners{a.id};
  for (int j = 1; j <= 3; ++j) {
    int tr = trackStep(s.L, s.t, d * j);
    auto hits = inWindow(r, {s.L, tr, lo, hi}, 0, 0);
    if (hits.size() != 1 || !owners.insert(hits.front().id).second)
      break;
    auto b = hits.front();
    auto q = r.view.tree(b.id).runs[b.index];
    lo = max(lo, q.a);
    hi = min(hi, q.b);
    if (lo >= hi)
      break;
    shifts.emplace_back(b, trackStep(s.L, tr, d));
  }
  return shifts.size() > 1 ? shiftSet(r, shifts) : Patch{};
}
} // namespace brx
