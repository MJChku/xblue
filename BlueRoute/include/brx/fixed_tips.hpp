// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/tech.hpp"

namespace brx {
// The ORFS M4/M5 tip rule expands the fixed polygon by 48 nm across the
// track. Off-grid PG via enclosures can reach a wire even when their side
// gap exceeds the ordinary 40 nm corner rule. Record only ends, not a
// same-track blockage: a long parallel wire may legally pass these shapes.
struct FixedEnds {
  vector<int> low, high;
};
inline array<unordered_map<int, FixedEnds>, NL> fixedEnds;
inline void recordFixedEnds(int l, int tr, int lo, int hi) {
  auto &ends = fixedEnds[l][tr];
  ends.low.push_back(lo);
  ends.high.push_back(hi);
}
inline void sortFixedEnds() {
  for (auto &layer : fixedEnds)
    for (auto &[track, ends] : layer)
      for (auto list : {&ends.low, &ends.high}) {
        sort(list->begin(), list->end());
        list->erase(unique(list->begin(), list->end()), list->end());
      }
}
inline pair<int, int> fitFixedEnds(int l, int tr, int lo, int hi) {
  auto it = fixedEnds[l].find(tr);
  if (it == fixedEnds[l].end())
    return {lo, hi};
  int gap = asap7::cornerNm[l] * KS;
  const auto &ends = it->second;
  auto nearLow = upper_bound(ends.high.begin(), ends.high.end(), lo - gap);
  auto nearHigh = lower_bound(ends.low.begin(), ends.low.end(), hi + gap);
  if (nearLow != ends.high.end() && *nearLow <= lo)
    lo = *nearLow - KS;
  if (nearHigh != ends.low.begin() && *prev(nearHigh) >= hi)
    hi = *prev(nearHigh) + KS;
  return {lo, hi};
}
} // namespace brx
