// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/polygon_fit.hpp"

namespace brx {
static bool cutConflict(Via a, Via b) { return a.k == b.k && asap7::cutConflict(a.k, a.x - b.x, a.y - b.y); }
bool cleanCuts(int id, const Tree &t, const View &view) {
  for (size_t vi = 0; vi < t.cuts.size(); ++vi) {
    auto v = t.cuts[vi];
    if (v.x < 0 || v.y < 0 || v.x > DIEX || v.y > DIEY || v.x % KS || v.y % KS)
      return false;
    for (int l : {v.k - 1, v.k})
      if (l >= 0 && !onTrack(l, cross(l, v)))
        return false;
    if (!v.k &&
        any_of(t.pins.begin(), t.pins.end(), [&](Cand a) { return a.via == 2 && a.x == v.x && a.y == v.y; }))
      continue; // Native M2 access has no lower cut in the DEF.
    if (!v.k &&
        none_of(t.pins.begin(), t.pins.end(), [&](Cand a) { return a.via == 0 && a.x == v.x && a.y == v.y; }))
      return false;
    const auto &grid = CUT[v.k];
    if (grid.excluded(v.x, v.y))
      return false;
    for (int x = max(0, (v.x - grid.D) >> grid.sh); x <= min(grid.nx - 1, (v.x + grid.D) >> grid.sh); ++x)
      for (int y = max(0, (v.y - grid.D) >> grid.sh); y <= min(grid.ny - 1, (v.y + grid.D) >> grid.sh); ++y)
        for (auto b : grid.cells[size_t(x) * grid.ny + y])
          if (!view.shadowed(b.net) && cutConflict(v, {v.k, b.x, b.y}))
            return false;
    for (size_t j = 0; j < vi; ++j)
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
