// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/moves.hpp"

namespace brx {
Patch box(const Request &r) {
  // All runs on this layer completely inside the box are free to move.
  // Connections through its boundary are held at their original external sites.
  auto a = anchor(r);
  auto s = r.view.tree(a.id).runs[a.index];
  int mid = (s.a + s.b) / 2, half = 6 * LI[s.L].tp;
  auto hits = inWindow(r, {s.L, s.t, mid - half, mid + half}, 2, 0);
  Patch p;
  for (auto b : hits) {
    auto q = r.view.tree(b.id).runs[b.index];
    if (q.a < mid - half || q.b > mid + half)
      continue;
    auto [it, inserted] = p.try_emplace(b.id, r.view.tree(b.id));
    auto &t = it->second;
    int target = preferredTrack(t, b.id, b.index);
    if (!onTrack(q.L, target) || abs(target - s.t) > 2 * LI[q.L].tp || target == q.t) {
      if (inserted)
        p.erase(it);
      continue;
    }
    if (!shiftRun(t, b.id, b.index, target))
      return {};
  }
  return p;
}
} // namespace brx
