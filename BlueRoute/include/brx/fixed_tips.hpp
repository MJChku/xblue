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
inline array<unordered_map<int, FixedEnds>, NLMAX> fixedEnds;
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
// The tips of off-track macro leads, on the tracks recorded in fixedEnds.
// A wire end may pass such a tip (fitFixedEnds), but a cut landing's pad
// is its own rectangle to OpenROAD's corner check: a pad whose end lies
// within the convex-corner spacing before a tip cannot be repaired by a
// longer wire.
inline array<unordered_map<int, FixedEnds>, NLMAX> leadTips;
// Whether the pad [lo, hi] on track tr of layer l ends within the corner
// spacing before a lead tip, with extra tips (a lead not yet installed).
inline bool padFacesLeadTip(int l, int tr, int lo, int hi, const vector<int> &low = {},
                            const vector<int> &high = {}) {
  int gap = rule::corner[l] * KS;
  if (!gap)
    return false;
  auto faces = [&](const vector<int> &lows, const vector<int> &highs) {
    for (int e : lows)
      if (e >= hi && e < hi + gap)
        return true;
    for (int e : highs)
      if (e <= lo && e > lo - gap)
        return true;
    return false;
  };
  if (faces(low, high))
    return true;
  auto it = leadTips[l].find(tr);
  if (it == leadTips[l].end())
    return false;
  const auto &ends = it->second;
  auto a = lower_bound(ends.low.begin(), ends.low.end(), hi);
  if (a != ends.low.end() && *a < hi + gap)
    return true;
  auto b = upper_bound(ends.high.begin(), ends.high.end(), lo);
  return b != ends.high.begin() && *prev(b) > lo - gap;
}
inline pair<int, int> fitFixedEnds(int l, int tr, int lo, int hi) {
  auto it = fixedEnds[l].find(tr);
  if (it == fixedEnds[l].end())
    return {lo, hi};
  int gap = rule::corner[l] * KS;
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
