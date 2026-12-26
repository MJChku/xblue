// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/constructor.hpp"

#include "brx/pipeline.hpp"
#include "brx/physical.hpp"

#include "brx/route_windows.hpp"
#include "brx/twig_batches.hpp"
#include "brx/refinement.hpp"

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
  if (anyNdr)
    brx::prepareNdrTapers();
  for (auto &N : NETS)
    N.halo = N.crit; // HALO=2: coupling halo on every critical net
  for (auto &n : NETS)
    if (n.ndr)
      n.halo = n.crit = true;
  {
    gClk = true;
    // NDR nets first: their rule spacing is hard, the coupling halos of the
    // other critical nets only a preference.
    for (int pass = anyNdr ? 0 : 1; pass < 2; ++pass)
      for (int id : order)
        if (NETS[id].crit && NETS[id].terms.size() >= 2 && hardNdr(id) == !pass) {
          RS[0].routeNet(id, false);
          // An NDR wire takes its neighbour tracks too: a pin among earlier
          // NDR trees may have no way out inside the net's own window.
          // Continue the tree with the whole die open before the next net.
          if (!pass && NETS[id].opens) {
            // Use the same search allowance as a late tree-only repair.
            gWork = 0;
            gWorkCap = max(8192LL, 128 * repairSpan(NETS[id]));
            RS[0].routeNet(id, true);
            gWorkCap = 0;
          }
        }
    gClk = false;
  }
  cerr << "[construction] critical nets routed\n";
  // A macro edge has fixed obstructions on its inside and tightly pitched
  // pin escapes on its outside. Complete those connections while their
  // reserved crossing still has room to enter the ordinary routing grid.
  vector<bool> macroNet(NETS.size());
  vector<int> interfaces;
  for (int id : order) {
    const auto &n = NETS[id];
    if (!n.crit && n.terms.size() >= 2 &&
        any_of(n.terms.begin(), n.terms.end(), [](const Term &t) { return t.macroPort; })) {
      interfaces.push_back(id);
      macroNet[id] = true;
    }
  }
  int pad = 1 << BSH;
  for (const auto &l : LI)
    pad = max(pad, int(13LL * l.tp / 10));
  auto netWindow = [pad](const Net &n) {
    array<int, 4> w{n.bx0 - netMargin, n.by0 - netMargin, n.bx1 + netMargin, n.by1 + netMargin};
    for (const auto &t : n.terms)
      for (auto [l, tr, a, b] : t.resv) {
        w[0] = min(w[0], LI[l].vert ? tr : a);
        w[1] = min(w[1], LI[l].vert ? a : tr);
        w[2] = max(w[2], LI[l].vert ? tr : b);
        w[3] = max(w[3], LI[l].vert ? b : tr);
      }
    return array<int, 4>{w[0] - pad, w[1] - pad, w[2] + pad, w[3] + pad};
  };
  // Each interface net joins its components before the next one routes:
  // a bridge may cross any part of the die, so later nets must see it.
  double macroStart = now(), macroCpu = cpuNow();
  for (int id : interfaces) {
    RS.front().routeNet(id, false);
    joinComponents(id, false);
  }
  if (!interfaces.empty()) {
    cerr << "[phase] macro routes and joins " << now() - macroStart << " s\n";
    cerr << "[cpu] macro routes and joins " << cpuNow() - macroCpu << " s\n";
    cerr << "[construction] routed " << interfaces.size() << " macro interface nets before local packing\n";
  }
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
  double tiles = now(), tilesCpu = cpuNow();
  routeWindows(
      tiled.size(), threads, [&](int i) { return netWindow(NETS[tiled[i]]); },
      [&](int i) { RS[omp_get_thread_num()].routeNet(tiled[i], false); });
  cerr << "[phase] tile routes " << now() - tiles << " s\n";
  cerr << "[cpu] tile routes " << cpuNow() - tilesCpu << " s\n";
  cerr << "[construction] local tiles routed, " << serial.size() << " nets in twig packing\n";
  double twigs = now(), twigsCpu = cpuNow();
  Router &R = RS.front();
  {
    vector<int> active(serial.size()), nextA;
    iota(active.begin(), active.end(), 0);
    vector<Router::TwigDistances> distances(serial.size());
    for (int id : serial)
      R.netInit(id);
#pragma omp parallel for schedule(dynamic, 16)
    for (int i = 0; i < (int)active.size(); i++)
      RS[omp_get_thread_num()].netPick(serial[i], distances[i], -1);
    // Steps of one sweep have disjoint windows and run together; see
    // TwigBatches for why a lower-priority neighbor waits.
    TwigBatches batches;
    vector<int> chosen;
    while (!active.empty()) {
      nextA.clear();
      for (int i : active) {
        int id = serial[i];
        if (NETS[id].pu < 0)
          R.releaseNet(id);
        else
          nextA.push_back(i);
      }
      batches.select(
          nextA,
          [&](int i) {
            const auto &w = NETS[serial[i]].pw;
            return array<int, 4>{w[0], w[1], w[2], w[3]};
          },
          chosen);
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
  cerr << "[phase] twig packing " << now() - twigs << " s\n";
  cerr << "[cpu] twig packing " << cpuNow() - twigsCpu << " s\n";
  cerr << "[construction] twig packing finished\n";
  complete(order);
}
