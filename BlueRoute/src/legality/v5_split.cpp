// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/window_rules.hpp"

namespace brx {
namespace {
// Keep both existing approaches. A gap between contacts on the original
// M6 row isolates the V5. The M7 return columns need not straddle that cut.
bool joinRows(int id, const Tree &base, int index, Seg left, Seg right, int west, int east, size_t limit) {
  const auto old = base.runs[index];
  if (left.a > left.b || right.a > right.b || right.a - left.b < 2 * LI[4].pad + LI[4].S ||
      !contains(left, west) || !contains(right, east))
    return false;
  for (auto v : base.cuts)
    if ((v.k == 4 || v.k == 5) && v.x == old.t && contains(old, v.y) && !contains(left, v.y) &&
        !contains(right, v.y))
      return false;
  for (int x : {west, east})
    if (CUT[5].check(old.t, x, id) < 0)
      return false;
  for (int step = 1; step <= 12; ++step)
    for (int sign : {-1, 1}) {
      int row = trackStep(4, old.t, sign * step);
      if (!onTrack(4, row) || !OCC[4].isFree(row, west - LI[4].pad, east + LI[4].pad, id))
        continue;
      int bottom = min(row, old.t), top = max(row, old.t);
      if (!OCC[5].isFree(west, bottom - LI[5].pad, top + LI[5].pad, id) ||
          !OCC[5].isFree(east, bottom - LI[5].pad, top + LI[5].pad, id) || CUT[5].check(row, west, id) < 0 ||
          CUT[5].check(row, east, id) < 0)
        continue;
      Patch patch{{id, base}};
      auto &t = patch.at(id);
      t.runs[index] = left;
      t.runs.push_back(right);
      t.runs.push_back({4, row, west, east});
      for (int col : {west, east}) {
        t.runs.push_back({5, col, bottom, top});
        t.cuts.push_back({5, old.t, col});
        t.cuts.push_back({5, row, col});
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
    if (s.L != 4 || s.t != v.x || !contains(s, v.y))
      continue;
    vector<int> columns;
    for (int c = trackCeil(5, s.a); onTrack(5, c) && c <= s.b; c = trackStep(5, c, 1))
      columns.push_back(c);
    stable_sort(columns.begin(), columns.end(), [&](int a, int b) { return abs(a - v.y) < abs(b - v.y); });
    for (int col : columns) {
      // Split farther inside the original wire. This retains the facing
      // direction of both V5s when they are already at opposite ends.
      for (int spacing = 2; spacing <= 4; ++spacing) {
        int east = trackStep(5, col, spacing);
        if (!onTrack(5, east) || east > s.b)
          continue;
        if (joinRows(id, t, i, {4, s.t, s.a, col}, {4, s.t, east, s.b}, col, east, remaining))
          return true;
      }
    }
    // On a through-wire the gap must start at the cut itself. Choose the
    // return columns independently, allowing one to pass a congested exit.
    const int gap = 2 * LI[4].pad + LI[4].S;
    for (int radius = 0; radius <= 16; ++radius)
      for (int a = 0; a <= radius; ++a) {
        int west = trackStep(5, trackFloor(5, v.y - gap), -a);
        int east = trackStep(5, trackCeil(5, v.y + gap), radius - a);
        if (!onTrack(5, west) || !onTrack(5, east))
          continue;
        for (bool keepLeft : {true, false})
          if (joinRows(id, t, i, {4, s.t, min(s.a, west), keepLeft ? v.y : west},
                       {4, s.t, keepLeft ? east : v.y, max(s.b, east)}, west, east, remaining))
            return true;
      }
  }
  return false;
}
} // namespace brx
