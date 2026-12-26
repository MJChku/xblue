// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/window_rules.hpp"

namespace brx {
namespace {
// Keep both existing approaches. A gap between contacts on the original
// M6 row isolates the V5. The M7 return columns need not straddle that cut.
bool joinRows(int id, const Tree &base, int index, Seg left, Seg right, int west, int east, size_t limit) {
  const auto old = base.runs[index];
  if (left.a > left.b || right.a > right.b || right.a - left.b < 2 * LI[FLUSH].pad + LI[FLUSH].S ||
      !contains(left, west) || !contains(right, east))
    return false;
  for (auto v : base.cuts)
    if ((v.k == FLUSH || v.k == FLUSH + 1) && v.x == old.t && contains(old, v.y) && !contains(left, v.y) &&
        !contains(right, v.y))
      return false;
  for (int x : {west, east})
    if (CUT[FLUSH + 1].check(old.t, x, id) < 0)
      return false;
  for (int step = 1; step <= 12; ++step)
    for (int sign : {-1, 1}) {
      int row = trackStep(FLUSH, old.t, sign * step);
      if (!onTrack(FLUSH, row) || !OCC[FLUSH].isFree(row, west - LI[FLUSH].pad, east + LI[FLUSH].pad, id))
        continue;
      int bottom = min(row, old.t), top = max(row, old.t);
      if (!OCC[FLUSH + 1].isFree(west, bottom - LI[FLUSH + 1].pad, top + LI[FLUSH + 1].pad, id) ||
          !OCC[FLUSH + 1].isFree(east, bottom - LI[FLUSH + 1].pad, top + LI[FLUSH + 1].pad, id) || CUT[FLUSH + 1].check(row, west, id) < 0 ||
          CUT[FLUSH + 1].check(row, east, id) < 0)
        continue;
      Patch patch{{id, base}};
      auto &t = patch.at(id);
      t.runs[index] = left;
      t.runs.push_back(right);
      t.runs.push_back({FLUSH, row, west, east});
      for (int col : {west, east}) {
        t.runs.push_back({FLUSH + 1, col, bottom, top});
        t.cuts.push_back({FLUSH + 1, old.t, col});
        t.cuts.push_back({FLUSH + 1, row, col});
      }
      if (legalLocalEdit(id, patch, false) && blockedLandings(id, t).size() < limit) {
        publish(patch);
        return true;
      }
    }
  return false;
}
} // namespace
bool splitV5(int id, Via v, size_t remaining) {
  const auto &t = layouts[id];
  for (int i = 0; i < int(t.runs.size()); ++i) {
    const auto s = t.runs[i];
    if (s.L != FLUSH || s.t != v.x || !contains(s, v.y))
      continue;
    // The run's M7 columns, nearest the cut first, the lower one first at
    // equal distance.
    int below = trackFloor(FLUSH + 1, v.y), above = trackCeil(FLUSH + 1, v.y);
    if (below == above)
      above = trackStep(FLUSH + 1, above, 1);
    auto nextColumn = [&](int &col) {
      bool low = onTrack(FLUSH + 1, below) && below >= s.a, high = onTrack(FLUSH + 1, above) && above <= s.b;
      if (!low && !high)
        return false;
      if (low && (!high || v.y - below <= above - v.y))
        col = below, below = trackStep(FLUSH + 1, below, -1);
      else
        col = above, above = trackStep(FLUSH + 1, above, 1);
      return true;
    };
    auto splitAt = [&](int col) {
      // Split farther inside the original wire. This retains the facing
      // direction of both V5s when they are already at opposite ends.
      for (int spacing = 2; spacing <= 4; ++spacing) {
        int east = trackStep(FLUSH + 1, col, spacing);
        if (!onTrack(FLUSH + 1, east) || east > s.b)
          continue;
        if (joinRows(id, t, i, {FLUSH, s.t, s.a, col}, {FLUSH, s.t, east, s.b}, col, east, remaining))
          return true;
      }
      return false;
    };
    // The nearest 32 columns first: each costs legality checks, and a long
    // M6 run offers hundreds. The rest only if the through-wire split fails.
    int col, tried = 0;
    while (tried < 32 && nextColumn(col)) {
      ++tried;
      if (splitAt(col))
        return true;
    }
    // On a through-wire the gap must start at the cut itself. Choose the
    // return columns independently, allowing one to pass a congested exit.
    const int gap = 2 * LI[FLUSH].pad + LI[FLUSH].S;
    for (int radius = 0; radius <= 16; ++radius)
      for (int a = 0; a <= radius; ++a) {
        int west = trackStep(FLUSH + 1, trackFloor(FLUSH + 1, v.y - gap), -a);
        int east = trackStep(FLUSH + 1, trackCeil(FLUSH + 1, v.y + gap), radius - a);
        if (!onTrack(FLUSH + 1, west) || !onTrack(FLUSH + 1, east))
          continue;
        for (bool keepLeft : {true, false})
          if (joinRows(id, t, i, {FLUSH, s.t, min(s.a, west), keepLeft ? v.y : west},
                       {FLUSH, s.t, keepLeft ? east : v.y, max(s.b, east)}, west, east, remaining))
            return true;
      }
    while (nextColumn(col))
      if (splitAt(col))
        return true;
  }
  return false;
}
} // namespace brx
