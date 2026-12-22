// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include <algorithm>
#include <vector>

namespace brx {
// Physical coordinates in nm. Every relation is x[to] >= x[from] + gap.
// Longest-path propagation from the lower bounds finds a feasible point
// or proves that an upper bound or a positive cycle prevents one.
struct EndBound {
  int low, high, original;
};
struct EndGap {
  int from, to, gap;
};
inline bool solveEnds(const std::vector<EndBound> &bounds, const std::vector<EndGap> &gaps, int radius,
                      std::vector<int> &point) {
  point.clear();
  std::vector<int> high;
  for (auto b : bounds) {
    point.push_back(std::max(b.low, b.original - radius));
    high.push_back(std::min(b.high, b.original + radius));
    if (point.back() > high.back())
      return false;
  }
  for (size_t i = 0; i <= point.size(); ++i) {
    bool changed = false;
    for (auto g : gaps) {
      int want = point[g.from] + g.gap;
      if (want <= point[g.to])
        continue;
      if (want > high[g.to])
        return false;
      point[g.to] = want;
      changed = true;
    }
    if (!changed)
      return true;
  }
  return false;
}
} // namespace brx
