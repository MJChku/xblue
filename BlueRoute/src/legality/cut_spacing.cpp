// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/polygon_fit.hpp"

namespace brx {
static bool cutConflict(Via a, Via b) { return a.k == b.k && asap7::cutConflict(a.k, a.x - b.x, a.y - b.y); }
bool cleanCuts(int id, const Tree &t, const View &view, bool sorted) {
  size_t first = 0;
  for (size_t vi = 0; vi < t.cuts.size(); ++vi) {
    auto v = t.cuts[vi];
    if (v.k > NETS[id].routingTop)
      return false;
    if (v.x < 0 || v.y < 0 || v.x > DIEX || v.y > DIEY || v.x % KS || v.y % KS)
      return false;
    for (int l : {v.k - 1, v.k})
      if (l >= 0 && !onTrack(l, cross(l, v)))
        return false;
    if (!v.k) {
      auto match = [&](Cand a) { return !a.via && a.x == v.x && a.y == v.y; };
      if (none_of(t.pins.begin(), t.pins.end(), match) &&
          none_of(NETS[id].additionalAccess.begin(), NETS[id].additionalAccess.end(),
                  [&](auto p) { return match(p.second); }))
        return false;
    }
    const auto &grid = CUT[v.k];
    if (grid.excluded(v.x, v.y))
      return false;
    int state = grid.crossingState(v.x, v.y);
    if (state) {
      // An exact-only crossing can collide only with owners in its own
      // bucket. A private edit may shadow some or all of those owners.
      int radius = state == 128 ? 0 : grid.D;
      for (int x = max(0, (v.x - radius) >> grid.sh); x <= min(grid.nx - 1, (v.x + radius) >> grid.sh); ++x)
        for (int y = max(0, (v.y - radius) >> grid.sh); y <= min(grid.ny - 1, (v.y + radius) >> grid.sh); ++y)
          for (auto b : grid.cells[size_t(x) * grid.ny + y])
            if (cutConflict(v, {v.k, b.x, b.y}) && !view.shadowed(b.net))
              return false;
    }
    if (sorted)
      while (first < vi && (t.cuts[first].k < v.k || t.cuts[first].x <= v.x - grid.D))
        ++first;
    for (size_t j = first; j < vi; ++j)
      if (cutConflict(v, t.cuts[j]))
        return false;
    bool clean = true;
    view.local([&](int other, const Tree &q) {
      if (other != id)
        for (auto b : q.cuts)
          if (cutConflict(v, b))
            clean = false;
    });
    if (!clean)
      return false;
  }
  return true;
}

} // namespace brx
