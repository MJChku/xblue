// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/polygon_fit.hpp"

namespace brx {
bool shoveEnds(int id, Witness w) {
  static const Patch empty;
  View board{empty, empty};
  int l = w.layer, t = w.track * KS, a = w.along * KS;
  int radius = (asap7::gapNm[l] + asap7::minLengthNm[l]) * KS;
  for (auto ob : nearby(board, l, t, a - radius, a + radius)) {
    int owner = ob.net;
    if (owner < 0 || owner == id)
      continue;
    const auto &tree = layouts[owner];
    for (int i = 0; i < int(tree.runs.size()); ++i) {
      auto s = tree.runs[i];
      if (s.L != l || s.t != t || s.a - LI[l].pad != ob.lo || s.b + LI[l].pad != ob.hi)
        continue;
      int sign = ob.hi < a ? -1 : ob.lo > a ? 1 : 0;
      if (!sign)
        continue;
      for (int k = 0; k < int(tree.cuts.size()); ++k) {
        auto c = tree.cuts[k];
        if (!c.k || (c.k != l && c.k != l + 1) || cross(l, c) != t || !contains(s, along(l, c)) ||
            abs(along(l, c) - a) > radius)
          continue;
        int adj = c.k == l ? l - 1 : l + 1;
        for (int step = 1; step <= 6; ++step) {
          int newA = trackStep(adj, along(l, c), step * sign);
          if (!onTrack(adj, newA))
            continue;
          for (int hook : {2 * adj - l, l}) {
            if (hook < 0 || hook >= NL)
              continue;
            int center = trackFloor(hook, t);
            for (int dy : {0, -1, 1, -2, 2, -3, 3, -4, 4, -5, 5, -6, 6, -7, 7, -8, 8}) {
              int h = trackStep(hook, center, dy);
              Patch p{{id, layouts[id]}, {owner, tree}};
              if (!jogEnd(owner, p.at(owner), i, k, newA, hook, h))
                continue;
              View view{empty, p};
              if (!legalLocalEdit(owner, p, false))
                continue;
              auto &f = p.at(id);
              for (auto &r : f.runs)
                if (r.L == l && r.t == t && r.a - radius <= a && r.b + radius >= a)
                  fitPolygon(id, r, view, false);
              if (!legalLocalEdit(id, p, false) || !legalLocalEdit(owner, p, false))
                continue;
              if (physicalErrors(id, f, view).count(w) || windowErrors(id, f, view).count(w))
                continue;
              publish(p);
              return true;
            }
          }
        }
      }
    }
  }
  return false;
}
} // namespace brx
