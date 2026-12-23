// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/constructor.hpp"

#include "brx/pipeline.hpp"
#include "brx/physical.hpp"

#include "brx/route_windows.hpp"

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
  double macroRoute = 0, macroJoin = 0;
  constexpr size_t block = 256;
  vector<char> connected(block);
  for (size_t first = 0; first < interfaces.size(); first += block) {
    int count = min(block, interfaces.size() - first);
    double start = now();
    routeWindows(
        count, threads, [&](int j) { return netWindow(NETS[interfaces[first + j]]); },
        [&](int j) {
          int id = interfaces[first + j];
          RS[omp_get_thread_num()].routeNet(id, false);
          connected[j] = !NETS[id].opens && terminalsJoined(id, NETS[id]);
        });
    double routed = now();
    for (int j = 0; j < count; ++j)
      if (!connected[j] && !NETS[interfaces[first + j]].opens)
        joinComponents(interfaces[first + j], false);
    macroRoute += routed - start;
    macroJoin += now() - routed;
  }
  // Complete any still-open macro interfaces while their boundary escapes
  // can enter the channel, before admitting the ordinary signal nets.
  if (!interfaces.empty()) {
    bool previousR2 = r2on, previousShove = critShoveOK;
    completeOpenNets(interfaces);
    r2on = previousR2;
    critShoveOK = previousShove;
  }
  if (!interfaces.empty()) {
    cerr << "[phase] macro routes " << macroRoute << " s, component joins " << macroJoin << " s\n";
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
  double tiles = now();
  routeWindows(
      tiled.size(), threads, [&](int i) { return netWindow(NETS[tiled[i]]); },
      [&](int i) { RS[omp_get_thread_num()].routeNet(tiled[i], false); });
  cerr << "[phase] tile routes " << now() - tiles << " s\n";
  cerr << "[construction] local tiles routed, " << serial.size() << " nets in twig packing\n";
  double twigs = now();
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
    while (!active.empty()) {
      nextA.clear();
      for (int i : active) {
        if (NETS[serial[i]].pu < 0)
          R.releaseNet(serial[i]);
        else
          nextA.push_back(i);
      }
      active.swap(nextA);
      routeWindows(
          active.size(), threads,
          [&](int j) {
            const auto &w = NETS[serial[active[j]]].pw;
            return array<int, 4>{w[0] - pad, w[1] - pad, w[2] + pad, w[3] + pad};
          },
          [&](int j) {
            auto &worker = RS[omp_get_thread_num()];
            int i = active[j], id = serial[i];
            int pin = worker.netStep(id);
            worker.netPick(id, distances[i], pin);
          });
    }
  }
  cerr << "[phase] twig packing " << now() - twigs << " s\n";
  cerr << "[construction] twig packing finished\n";
  complete(order);
}
