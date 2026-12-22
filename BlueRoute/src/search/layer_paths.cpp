// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/embedding.hpp"

void genPlans(int L0, int kind, int Lt, long long dist, vector<vector<int>> &out) {
  out.clear();
  int D = dist < pld1 ? 1 : dist < pld2 ? 2 : dist < pld3 ? 3 : 4;
  if (gClk)
    D = min(MAXL, dist < clkShort ? 1 : dist < clkMid ? 3 : 5);
  vector<pair<int, vector<int>>> all;
  vector<int> cur{L0};
  function<void()> rec = [&]() {
    int last = cur.back();
    bool okEnd = kind == 0 ? last == Lt : abs(last - Lt) == 1;
    // ASAP7: M2 runs along the cell rows over the pins; use it only for the pin stubs at the ends
    if (okEnd) {
      for (size_t i = 1; i + 1 < cur.size(); i++)
        if (cur[i] == 0)
          okEnd = false;
      if (cur.size() == 1 && cur[0] == 0 && dist > m2Direct)
        okEnd = false;
    }
    if (okEnd) {
      int top = *max_element(cur.begin(), cur.end());
      int kk = (int)cur.size() - 1;
      int lw = gClk ? clkLayW : layW;
      int cost =
          kk * (gClk ? clkVia : viaW) + lw * abs(top - D) + (top < D ? (gClk ? 2 : lowPen) * (D - top) : 0);
      // penalize going down below the start then up, and zig-zags
      for (size_t i = 2; i < cur.size(); i++)
        if (cur[i] == cur[i - 2] && cur[i - 1] > cur[i] && i + 1 < cur.size() && cur[i + 1] > cur[i])
          cost += 3;
      all.push_back({cost, cur});
    }
    if ((int)cur.size() >= (gClk ? max(maxSegs, 11) : maxSegs))
      return;
    for (int d : {-1, 1}) {
      int n = last + d;
      if (n < 0 || n > MAXL)
        continue;
      cur.push_back(n);
      rec();
      cur.pop_back();
    }
  };
  rec();
  stable_sort(all.begin(), all.end(), [](auto &a, auto &b) { return a.first < b.first; });
  for (auto &p : all)
    out.push_back(p.second);
}
