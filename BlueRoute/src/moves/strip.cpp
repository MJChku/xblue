// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/moves.hpp"

namespace brx {
Patch strip(const Request &r) {
  auto a = anchor(r);
  auto s = r.view.tree(a.id).runs[a.index];
  auto hits = inWindow(r, {s.L, s.t, s.a, s.b}, 1, 0);
  if (hits.size() < 2 || hits.size() > 4)
    return {};
  sort(hits.begin(), hits.end(),
       [&](auto x, auto y) { return r.view.tree(x.id).runs[x.index].t < r.view.tree(y.id).runs[y.index].t; });
  vector<int> slots;
  for (int d = -2; d <= 2; ++d) {
    int tr = trackStep(s.L, s.t, d);
    if (onTrack(s.L, tr))
      slots.push_back(tr);
  }
  return assignTracks(r, hits, move(slots), true);
}
} // namespace brx
