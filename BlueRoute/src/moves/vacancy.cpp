// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/moves.hpp"

namespace brx {
Patch vacancy(const Request &r) {
  auto a = anchor(r);
  auto &t = r.view.tree(a.id);
  auto s = t.runs[a.index];
  int pref = preferredTrack(t, a.id, a.index);
  int direction = pref == s.t ? (r.pick & 1 ? 1 : -1) : (pref > s.t ? 1 : -1);
  for (int d = 1; d <= 4; ++d) {
    int tr = trackStep(s.L, s.t, d * direction);
    if (!onTrack(s.L, tr))
      break;
    auto hits = nearby(r.view, s.L, tr, s.a - LI[s.L].pad - LI[s.L].S, s.b + LI[s.L].pad + LI[s.L].S);
    if (hits.empty())
      return shiftSet(r, {{a, tr}});
  }
  return {};
}
} // namespace brx
