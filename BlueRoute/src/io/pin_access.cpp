// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/io/board_input.hpp"
namespace brx::io {
namespace {
bool covers(const vector<Shape> &shapes, int x, int y) {
  // Sweep vertical slabs of the via's 18 x 22 nm footprint; each slab
  // must be covered continuously in y by the union of the M1 rectangles.
  int left = x - 9, right = x + 9;
  while (left < right) {
    int next = right;
    for (const auto &s : shapes)
      if (s.layer == "M1") {
        if (s.x1 > left)
          next = min(next, s.x1);
        if (s.x2 > left)
          next = min(next, s.x2);
      }
    int low = y - 11;
    while (low < y + 11) {
      int high = low;
      for (const auto &s : shapes)
        if (s.layer == "M1" && s.x1 <= left && s.x2 >= next && s.y1 <= low)
          high = max(high, s.y2);
      if (high == low)
        return false;
      low = high;
    }
    left = next;
  }
  return true;
}
} // namespace
vector<Cand> accessPoints(const vector<Shape> &shapes) {
  vector<Cand> acc;
  auto columns = [&](int lo, int hi, auto fn) {
    auto it = TRK[1].begin() + lowerTrackIndex(1, lo * KS);
    for (; it != TRK[1].end() && *it <= hi * KS; ++it)
      fn(*it / KS);
  };
  set<int> rows;
  for (const auto &s : shapes)
    if (s.layer == "M1") {
      int lo = (s.y1 - 11) * KS, hi = (s.y2 + 11) * KS;
      for (auto t = TRK[0].begin() + lowerTrackIndex(0, lo); t != TRK[0].end() && *t <= hi; ++t)
        rows.insert(*t / KS);
    }
  for (int y : rows) {
    set<int> xs;
    for (auto &s : shapes)
      if (s.layer == "M1" && s.x2 - s.x1 >= 18 && s.y1 <= y + 11 && s.y2 >= y - 11) {
        xs.insert((s.x1 + s.x2 + 1) / 2);
        columns(s.x1 + 9, s.x2 - 9, [&](int x) { xs.insert(x); });
      }
    for (int x : xs)
      if (covers(shapes, x, y))
        acc.push_back({y * KS, x * KS, 0});
  }
  for (auto &s : shapes)
    if (s.layer == "M2" && s.y2 - s.y1 == 18) {
      for (int track = trackCeil(0, (s.y1 + 9) * KS); onTrack(0, track) && track <= (s.y2 - 9) * KS;
           track = trackStep(0, track, 1)) {
        size_t before = acc.size();
        columns(s.x1 + 14, s.x2 - 14, [&](int x) { acc.push_back({track, x * KS, 2}); });
        // A native M2 pin can enter its escape stub at an off-column
        // point. Only the subsequent M2/M3 cut must be on an M3 column.
        if (acc.size() == before)
          acc.push_back({track, (s.x1 + (s.x2 - s.x1) / 2) * KS, 2});
      }
    }
  return acc;
}
} // namespace brx::io
