// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/constructor.hpp"

#include "brx/pipeline.hpp"

void construct(int threads) {
  vector<int> order(NETS.size());
  iota(order.begin(), order.end(), 0);
  stable_sort(order.begin(), order.end(), [](int a, int b) { return NETS[a].hpwl < NETS[b].hpwl; });
  const int G = 8192 + 1024;
  struct Lv {
    int sh, off;
  };
  vector<Lv> levels;
  for (int sh = 17; sh <= 18; sh++) {
    levels.push_back({sh, 0});
    levels.push_back({sh, 1});
  }
  int nL = (int)levels.size();
  // per level, per color: map tile -> nets
  vector<vector<map<long long, vector<int>>>> buckets(nL, vector<map<long long, vector<int>>>(4));
  vector<int> serial;
  vector<Router> RS(max(1, threads));
  globalPlan();
  for (auto &N : NETS)
    N.halo = N.crit; // HALO=2: coupling halo on every critical net
  for(auto &n:NETS)if(n.ndr)n.halo=n.crit=true;
  {
    gClk = true;
    for (int id : order)
      if (NETS[id].crit && NETS[id].terms.size() >= 2) {
        RS[0].routeNet(id, false);
      }
    gClk = false;
  }
  for (int id : order) {
    Net &N = NETS[id];
    if (N.terms.size() < 2)
      continue;
    if (N.crit)
      continue;
    int wx0 = max(0, N.bx0 - netMargin), wy0 = max(0, N.by0 - netMargin);
    int wx1 = min(DIEX, N.bx1 + netMargin), wy1 = min(DIEY, N.by1 + netMargin);
    bool placed = false;
    for (int l = 0; l < nL && !placed; l++) {
      int S = 1 << levels[l].sh, o = levels[l].off ? S / 2 : 0;
      int tx = (wx0 + o) >> levels[l].sh, ty = (wy0 + o) >> levels[l].sh;
      if (((wx1 + o) >> levels[l].sh) != tx || ((wy1 + o) >> levels[l].sh) != ty)
        continue;
      if (wx0 + o - tx * S < G || (tx + 1) * S - (wx1 + o) < G)
        continue;
      if (wy0 + o - ty * S < G || (ty + 1) * S - (wy1 + o) < G)
        continue;
      int color = (tx & 1) | ((ty & 1) << 1);
      buckets[l][color][((long long)tx << 32) | ty].push_back(id);
      placed = true;
    }
    if (!placed)
      serial.push_back(id);
  }
  for (int l = 0; l < nL; ++l)
    for (int color = 0; color < 4; ++color) {
      vector<const vector<int> *> tiles;
      for (const auto &tile : buckets[l][color])
        tiles.push_back(&tile.second);
#pragma omp parallel for schedule(dynamic)
      for (size_t t = 0; t < tiles.size(); ++t) {
        Router &worker = RS[omp_get_thread_num()];
        for (int id : *tiles[t])
          worker.routeNet(id, false);
      }
    }
  Router &R = RS.front();
  {
    const int H = (1 << (BSH - 1)) + 2048;
    const int CS = 14; // 16k cells
    int gx = (DIEX >> CS) + 2, gy = (DIEY >> CS) + 2;
    vector<int> active = serial, nextA;
    for (int id : active)
      R.netInit(id);
#pragma omp parallel for schedule(dynamic, 16)
    for (int i = 0; i < (int)active.size(); i++)
      RS[omp_get_thread_num()].netPick(active[i]);
    vector<unsigned char> mark((size_t)gx * gy, 0);
    vector<int> chosen;
    while (!active.empty()) {
      fill(mark.begin(), mark.end(), 0);
      chosen.clear();
      nextA.clear();
      for (int id : active) {
        Net &N = NETS[id];
        if (N.pu < 0) {
          R.releaseNet(id);
          continue;
        }
        nextA.push_back(id);
        int wx0 = max(0, N.pw[0] - H) >> CS, wy0 = max(0, N.pw[1] - H) >> CS;
        int wx1 = min(DIEX, N.pw[2] + H) >> CS, wy1 = min(DIEY, N.pw[3] + H) >> CS;
        bool hit = false;
        for (int x = wx0; x <= wx1 && !hit; x++)
          for (int y = wy0; y <= wy1; y++)
            if (mark[(size_t)x * gy + y]) {
              hit = true;
              break;
            }
        if (hit)
          continue;
        chosen.push_back(id);
        for (int x = wx0; x <= wx1; x++)
          for (int y = wy0; y <= wy1; y++)
            mark[(size_t)x * gy + y] = 1;
      }
      active.swap(nextA);
      if (chosen.empty())
        continue;
#pragma omp parallel for schedule(dynamic, 1)
      for (int i = 0; i < (int)chosen.size(); i++) {
        Router &RT = RS[omp_get_thread_num()];
        Net &N = NETS[chosen[i]];
        RT.netStep(chosen[i]);
        RT.netPick(chosen[i]);
      }
    }
  }
  complete(order);
}
