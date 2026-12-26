// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/embedding.hpp"
#include <mutex>

namespace {
using LayerPlans = vector<vector<int>>;
LayerPlans enumerate(int L0, int kind, int Lt, int D, bool direct, bool clock) {
  LayerPlans out;
  vector<pair<int, vector<int>>> all;
  vector<int> cur{L0};
  function<void()> rec = [&]() {
    int last = cur.back();
    bool okEnd = kind == 0 ? last == Lt : abs(last - Lt) == 1;
    // Layer 0 runs along the cell rows over the pins; use it only for the pin stubs at the ends
    if (okEnd) {
      for (size_t i = 1; i + 1 < cur.size(); i++)
        if (cur[i] == 0)
          okEnd = false;
      if (cur.size() == 1 && cur[0] == 0 && !direct)
        okEnd = false;
    }
    if (okEnd) {
      int top = *max_element(cur.begin(), cur.end());
      int kk = 0;
      for (size_t i = 1; i < cur.size(); i++)
        kk += rule::viaWeight[max(cur[i], cur[i - 1])];
      int lw = clock ? clkLayW : layW;
      int cost =
          kk * (clock ? clkVia : viaW) + lw * abs(top - D) + (top < D ? (clock ? 2 : lowPen) * (D - top) : 0);
      // penalize going down below the start then up, and zig-zags
      for (size_t i = 2; i < cur.size(); i++)
        if (cur[i] == cur[i - 2] && cur[i - 1] > cur[i] && i + 1 < cur.size() && cur[i + 1] > cur[i])
          cost += 3;
      all.push_back({cost, cur});
    }
    if ((int)cur.size() >= (clock ? max(maxSegs, 11) : maxSegs))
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
  return out;
}
} // namespace

// Embeddings share a layer sequence whenever all distance and clock bands
// agree. The ranking and tie order depend only on these discrete inputs.
const vector<vector<int>> &layerPlans(int from, int kind, int to, long long distance) {
  int level = distance < pld1 ? 1 : distance < pld2 ? 2 : distance < pld3 ? 3 : 4;
  // An NDR wire takes gNdrTracks tracks: its distance bands count its
  // length that many times over.
  if (gClk) {
    long long span = distance * gNdrTracks;
    level = min(MAXL, span < clkShort ? 1 : span < clkMid ? 3 : 5);
  }
  bool direct = distance <= m2Direct;
  struct Entry {
    std::once_flag built;
    LayerPlans routes;
  };
  static Entry table[NLMAX][2][NLMAX][NLMAX][2][2];
  auto &entry = table[from][kind][to][level][direct][gClk];
  std::call_once(entry.built, [&] { entry.routes = enumerate(from, kind, to, level, direct, gClk); });
  return entry.routes;
}
