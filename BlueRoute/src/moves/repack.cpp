// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/moves.hpp"

namespace brx {
Patch repack(const Request &r) {
  auto a = anchor(r);
  auto s = r.view.tree(a.id).runs[a.index];
  int mid = (s.a + s.b) / 2, width = LI[s.L].tp;
  auto hits = inWindow(r, {s.L, s.t, mid - width, mid + width}, 1, 0);
  if (hits.size() > 3 || hits.empty())
    return {};
  vector<int> slots;
  for (int d = -2; d <= 2; ++d) {
    int tr = trackStep(s.L, s.t, d);
    if (onTrack(s.L, tr))
      slots.push_back(tr);
  }
  return assignTracks(r, hits, move(slots), false);
}
} // namespace brx
