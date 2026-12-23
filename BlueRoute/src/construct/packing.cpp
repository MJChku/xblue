// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/constructor.hpp"

#include "brx/pipeline.hpp"

namespace {
// Two tile routes can interact only inside their routing windows, including
// the surrounding spacing checks and occupancy buckets. Keep the original
// order on every shared spatial cell, and release each route as soon as its
// predecessors finish. This also permits overlap across level/color barriers.
class TileRoutes {
  const vector<int> &ids;
  vector<Router> &routers;
  vector<vector<int>> successors;
  vector<int> waiting;

  void route(int i) {
    while (i >= 0) {
      routers[omp_get_thread_num()].routeNet(ids[i], false);
      int next = -1;
      for (int j : successors[i]) {
        int remaining;
#pragma omp atomic capture seq_cst
        remaining = --waiting[j];
        if (remaining)
          continue;
        if (next < 0)
          next = j;
        else {
#pragma omp task firstprivate(j)
          route(j);
        }
      }
      i = next;
    }
  }

public:
  TileRoutes(const vector<int> &ids, vector<Router> &routers)
      : ids(ids), routers(routers), successors(ids.size()), waiting(ids.size()) {}
  void run() {
    if (ids.size() < 256 || routers.size() == 1) {
      for (int id : ids)
        routers.front().routeNet(id, false);
      return;
    }
    constexpr int shift = 13;
    constexpr int margin = netMargin + (1 << BSH) + 4096;
    int ny = (DIEY >> shift) + 1;
    vector<int> last(size_t((DIEX >> shift) + 1) * ny, -1), seen(ids.size(), -1), roots;
    for (int i = 0; i < int(ids.size()); ++i) {
      const auto &n = NETS[ids[i]];
      int y0 = max(0, n.by0 - margin) >> shift, y1 = min(DIEY, n.by1 + margin) >> shift;
      int x0 = max(0, n.bx0 - margin) >> shift, x1 = min(DIEX, n.bx1 + margin) >> shift;
      for (int x = x0; x <= x1; ++x)
        for (int y = y0; y <= y1; ++y) {
          int &cell = last[size_t(x) * ny + y];
          if (cell >= 0 && seen[cell] != i) {
            successors[cell].push_back(i);
            seen[cell] = i;
            ++waiting[i];
          }
          cell = i;
        }
      if (!waiting[i])
        roots.push_back(i);
    }
#pragma omp parallel
#pragma omp single
    for (int i : roots) {
#pragma omp task firstprivate(i)
      route(i);
    }
  }
};
} // namespace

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
  for (auto &n : NETS)
    if (n.ndr)
      n.halo = n.crit = true;
  {
    gClk = true;
    for (int id : order)
      if (NETS[id].crit && NETS[id].terms.size() >= 2) {
        RS[0].routeNet(id, false);
      }
    gClk = false;
  }
  cerr << "[construction] critical nets routed\n";
  // A macro edge has fixed obstructions on its inside and tightly pitched
  // pin escapes on its outside. Complete those connections while their
  // reserved crossing still has room to enter the ordinary routing grid.
  vector<bool> macroNet(NETS.size());
  int macroCount = 0;
  for (int id : order) {
    auto &n = NETS[id];
    if (n.crit || n.terms.size() < 2 ||
        none_of(n.terms.begin(), n.terms.end(), [](const Term &t) { return t.macroPort; }))
      continue;
    macroNet[id] = true;
    ++macroCount;
    RS.front().routeNet(id, false);
    joinComponents(id, false);
  }
  if (macroCount)
    cerr << "[construction] routed " << macroCount << " macro interface nets before local packing\n";
  for (int id : order) {
    Net &N = NETS[id];
    if (N.terms.size() < 2)
      continue;
    if (N.crit || macroNet[id])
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
  vector<int> tiled;
  for (const auto &level : buckets)
    for (const auto &color : level)
      for (const auto &tile : color)
        tiled.insert(tiled.end(), tile.second.begin(), tile.second.end());
  TileRoutes(tiled, RS).run();
  cerr << "[construction] local tiles routed, " << serial.size() << " nets in twig packing\n";
  Router &R = RS.front();
  {
    // Keep the established conflict windows and greedy batch membership.
    const int H = (1 << 14) + 2048;
    const int CS = 14; // 16k cells
    int gx = (DIEX >> CS) + 2, gy = (DIEY >> CS) + 2;
    vector<int> active(serial.size()), nextA;
    iota(active.begin(), active.end(), 0);
    vector<Router::TwigDistances> distances(serial.size());
    for (int id : serial)
      R.netInit(id);
#pragma omp parallel for schedule(dynamic, 16)
    for (int i = 0; i < (int)active.size(); i++)
      RS[omp_get_thread_num()].netPick(serial[i], distances[i], -1);
    vector<unsigned char> mark((size_t)gx * gy, 0);
    vector<int> chosen;
    while (!active.empty()) {
      fill(mark.begin(), mark.end(), 0);
      chosen.clear();
      nextA.clear();
      for (int i : active) {
        int id = serial[i];
        Net &N = NETS[id];
        if (N.pu < 0) {
          R.releaseNet(id);
          continue;
        }
        nextA.push_back(i);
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
        chosen.push_back(i);
        for (int x = wx0; x <= wx1; x++)
          for (int y = wy0; y <= wy1; y++)
            mark[(size_t)x * gy + y] = 1;
      }
      active.swap(nextA);
      if (chosen.empty())
        continue;
      // Batch membership is fixed. Start the longest pending spans first
      // so that short connections can fill the tail of each parallel batch.
      auto extent = [&](int i) {
        const auto &w = NETS[serial[i]].pw;
        return (w[2] - w[0]) + (w[3] - w[1]);
      };
      sort(chosen.begin(), chosen.end(), [&](int a, int b) { return extent(a) > extent(b); });
#pragma omp parallel for schedule(dynamic, 1)
      for (int j = 0; j < (int)chosen.size(); ++j) {
        Router &worker = RS[omp_get_thread_num()];
        int i = chosen[j], id = serial[i];
        int pin = worker.netStep(id);
        worker.netPick(id, distances[i], pin);
      }
    }
  }
  cerr << "[construction] twig packing finished\n";
  complete(order);
}
