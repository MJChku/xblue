// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/window_rules.hpp"

namespace brx {
// Keep the M5 approach at its original coordinate. Split the M6 trunk
// beside the cut and join both halves via two M7 legs on a parallel row.
// Either half can carry the flush V5. This also permits reversing a wire
// at a congested endpoint without changing the terminal beneath it.
bool bypassV5(int id, Via v, size_t limit) {
  const auto &tree = layouts[id];
  auto found = find_if(tree.runs.begin(), tree.runs.end(),
                       [&](Seg s) { return s.L == 4 && s.t == v.x && contains(s, v.y); });
  if (found == tree.runs.end())
    return false;
  const Seg old = *found;
  size_t runIndex = found - tree.runs.begin();
  int clearance = 2 * LI[4].pad + LI[4].S;
  for (int distance : {0, 1, 2, 4}) {
    int west = trackStep(5, trackFloor(5, v.y - clearance), -distance);
    int east = trackStep(5, trackCeil(5, v.y + clearance), distance);
    if (!onTrack(5, west) || !onTrack(5, east))
      continue;
    for (int d : {-2, 2, -3, 3, -4, 4, -6, 6, -8, 8}) {
      int row = trackStep(4, v.x, d);
      if (!onTrack(4, row) || !OCC[4].isFree(row, west - LI[4].pad, east + LI[4].pad, id))
        continue;
      for (bool keepLeft : {true, false}) {
        int leftEnd = keepLeft ? v.y : west;
        int rightStart = keepLeft ? east : v.y;
        Patch patch{{id, tree}};
        auto &t = patch.at(id);
        t.runs[runIndex] = {4, old.t, min(old.a, west), leftEnd};
        t.runs.push_back({4, old.t, rightStart, max(east, old.b)});
        t.runs.push_back({4, row, west, east});
        for (int col : {west, east}) {
          t.runs.push_back({5, col, min(row, v.x), max(row, v.x)});
          t.cuts.push_back({5, v.x, col});
          t.cuts.push_back({5, row, col});
        }
        if (legalLocalEdit(id, patch, false) && blockedLandings(id, t).size() < limit) {
          publish(patch);
          return true;
        }
      }
    }
  }
  return false;
}
} // namespace brx
