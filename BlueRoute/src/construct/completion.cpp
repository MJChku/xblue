// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/constructor.hpp"

void completeOpenNets(const vector<int> &order) {
  Router router;
  r2on = false;
  vector<int> pending;
  for (int id : order)
    if (NETS[id].opens)
      pending.push_back(id);
  auto dropHalos = [&]() -> long long {
    long long nd = 0;
    int W = 4000;
    vector<array<int, 4>> box;
    for (int id : pending)
      for (auto &T : NETS[id].terms)
        if (!T.acc.empty())
          box.push_back({T.acc[0].x - W, T.acc[0].y - W, T.acc[0].x + W, T.acc[0].y + W});
    for (int ni = 0; ni < (int)NETS.size(); ni++) {
      Net &N = NETS[ni];
      // NDR halos carry a hard rule: only their soft taper halos drop
      auto &halos = hardNdr(ni) ? N.taperHaloIv : N.haloIv;
      if (halos.empty())
        continue;
      vector<array<int, 4>> keep;
      for (auto &h : halos) {
        const auto &Ly = LI[h[0]];
        int c = h[1]; // track coordinate
        int x0 = Ly.vert ? c : h[2], x1 = Ly.vert ? c : h[3], y0 = Ly.vert ? h[2] : c,
            y1 = Ly.vert ? h[3] : c;
        bool hit = false;
        for (auto &b : box)
          if (x1 >= b[0] && x0 <= b[2] && y1 >= b[1] && y0 <= b[3]) {
            hit = true;
            break;
          }
        if (hit) {
          OCC[h[0]].del(h[1], h[2], h[3], ni);
          nd++;
        } else
          keep.push_back(h);
      }
      halos.swap(keep);
    }
    return nd;
  };

  long long sinks = 0;
  for (const auto &net : NETS)
    sinks += max(0, int(net.terms.size()) - 1);
  const long long budget = 32 * sinks;
  int passes = getenv("BRX_PASSES") ? atoi(getenv("BRX_PASSES")) : 24, before = INT_MAX;
  // Late passes share a phase allowance. In particular, a handful of
  // sealed terminals cannot claim a full-chip allowance on every retry.
  long long left = 4 * budget;
  const bool jogs = jogEnable;
  for (int pass = 0; pass < passes; ++pass) {
    int remaining = pending.size();
    double start = now(), cpu = cpuNow();
    if (!remaining || (pass && left <= 0) || (pass > 4 && remaining == before))
      break;
    if (pass >= 4)
      jogEnable = true;
    before = remaining;
    cerr << "[completion] pass " << pass << " open nets " << remaining << "\n";
    if (pass)
      dropHalos();
    critShoveOK = pass >= 1;
    for (int id : pending) {
      if (pass && left <= 0)
        break;
      gWork = 0;
      gWorkCap = max(5000LL, budget / remaining) * max(1, pass);
      gWorkCap = min(gWorkCap, 2048 * repairSpan(NETS[id]));
      if (pass)
        gWorkCap = min(gWorkCap, left);
      gClk = NETS[id].crit;
      // A failed twig may require spare upper-layer capacity. Only retain
      // a wider routing stack for nets that actually use it.
      int preferred = NETS[id].routingTop;
      NETS[id].routingTop = MAXL;
      router.routeNet(id, true);
      NETS[id].routingTop = preferred;
      for (auto s : NETS[id].segs)
        NETS[id].routingTop = max(NETS[id].routingTop, s.L);
      gClk = false;
      if (pass)
        left -= gWork;
      gWorkCap = 0;
      if (!pass && NETS[id].opens)
        joinComponents(id, false);
    }
    pending.erase(remove_if(pending.begin(), pending.end(), [](int id) { return !NETS[id].opens; }),
                  pending.end());
    cerr << "[phase] completion pass " << pass << " " << now() - start << " s\n";
    cerr << "[cpu] completion pass " << pass << " " << cpuNow() - cpu << " s\n";
  }
  jogEnable = jogs;
}

void complete(const vector<int> &order) {
  completeOpenNets(order);
  double start = now(), cpu = cpuNow();
  completeGeometry(order);
  cerr << "[phase] component audit and bridges " << now() - start << " s\n";
  cerr << "[cpu] component audit and bridges " << cpuNow() - cpu << " s\n";
}
