// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/window_rules.hpp"

namespace brx {
// A short bridge can be trapped between occupied ends on its own row. Slide
// both of its contacts together, allowing one incident trunk to change columns.
// The unaffected portion of each tree retains its metal and its cut locations.
bool moveBridge(int id, Witness w) {
  const auto &old = layouts[id];
  int l = w.layer, tr = w.track * KS, a = w.along * KS;
  static const Patch empty;
  for (int i = 0; i < int(old.runs.size()); ++i) {
    auto s = old.runs[i];
    if (s.L != l || s.t != tr || a < s.a - LI[l].pad || a > s.b + LI[l].pad)
      continue;
    set<int> trunks;
    for (auto c : old.cuts) {
      if (!c.k || (c.k != l && c.k != l + 1) || cross(l, c) != tr || !contains(s, along(l, c)))
        continue;
      int adj = c.k == l ? l - 1 : l + 1;
      for (int j = 0; j < int(old.runs.size()); ++j) {
        auto q = old.runs[j];
        if (q.L == adj && q.t == cross(adj, c) && contains(q, along(adj, c)))
          trunks.insert(j);
      }
    }
    for (int delta : {-1, 1, -2, 2, -3, 3, -4, 4, -5, 5, -6, 6, -7, 7, -8, 8}) {
      Tree shifted = old;
      if (!translateTrunk(id, shifted, i, trackStep(l, tr, delta)))
        continue;
      Patch single{{id, shifted}};
      if (legalLocalEdit(id, single, false)) {
        View view{empty, single};
        const auto &candidate = single.at(id);
        if (!physicalErrors(id, candidate, view).count(w) && !windowErrors(id, candidate, view).count(w)) {
          publish(single);
          return true;
        }
      }
      for (int j : trunks) {
        auto q = shifted.runs[j];
        for (int d : {-1, 1, -2, 2, -3, 3, -4, 4}) {
          Patch p{{id, shifted}};
          auto &t = p.at(id);
          if (!translateTrunk(id, t, j, trackStep(q.L, q.t, d)) || !legalLocalEdit(id, p, false))
            continue;
          View view{empty, p};
          if (physicalErrors(id, t, view).count(w) || windowErrors(id, t, view).count(w))
            continue;
          publish(p);
          return true;
        }
      }
    }
  }
  return false;
}
} // namespace brx
