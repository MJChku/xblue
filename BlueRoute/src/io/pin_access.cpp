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
vector<Cand> accessPoints(const vector<Shape> &shapes, int row) {
  vector<Cand> acc;
  auto columns = [&](int lo, int hi, auto fn) {
    auto it = lower_bound(TRK[1].begin(), TRK[1].end(), lo * KS);
    for (; it != TRK[1].end() && *it <= hi * KS; ++it)
      fn(*it / KS);
  };
  for (int offset : {45, 81, 117, 153, 189, 225}) {
    int y = row + offset;
    if (!onTrack(0, y * KS))
      continue;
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
    if (s.layer == "M2" && s.y2 - s.y1 >= 18) {
      int y = (s.y1 + s.y2) / 2;
      if (onTrack(0, y * KS))
        columns(s.x1 + 14, s.x2 - 14, [&](int x) { acc.push_back({y * KS, x * KS, 2}); });
    }
  return acc;
}
} // namespace brx::io
