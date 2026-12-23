// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/tech.hpp"

// One sweep of twig packing. Nets are offered in priority order. A net
// steps only when its conflict window shares no cell with the window of a
// higher-priority net stepping in the same sweep. A lower-priority net next
// to a multi-pin net therefore waits while that net keeps stepping, and its
// remaining pins keep their surroundings. The selected windows are disjoint,
// so their steps commute and may run together.
class TwigBatches {
  static constexpr int margin = (1 << 14) + 2048, shift = 14;
  int ny = (DIEY >> shift) + 2;
  vector<unsigned char> mark;

public:
  TwigBatches() : mark(size_t((DIEX >> shift) + 2) * ny) {}
  // window(i) gives net i's twig window; chosen receives the stepping nets.
  template <class Window> void select(const vector<int> &offered, Window window, vector<int> &chosen) {
    fill(mark.begin(), mark.end(), 0);
    chosen.clear();
    for (int i : offered) {
      array<int, 4> w = window(i);
      int x0 = max(0, w[0] - margin) >> shift, y0 = max(0, w[1] - margin) >> shift;
      int x1 = min(DIEX, w[2] + margin) >> shift, y1 = min(DIEY, w[3] + margin) >> shift;
      bool hit = false;
      for (int x = x0; x <= x1 && !hit; ++x)
        for (int y = y0; y <= y1 && !hit; ++y)
          hit = mark[size_t(x) * ny + y];
      if (hit)
        continue;
      chosen.push_back(i);
      for (int x = x0; x <= x1; ++x)
        for (int y = y0; y <= y1; ++y)
          mark[size_t(x) * ny + y] = 1;
    }
  }
};
