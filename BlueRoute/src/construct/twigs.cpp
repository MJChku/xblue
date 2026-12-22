// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/constructor.hpp"

void Router::pdUpdate(Net &N, int bu, size_t nsB) {
  // path lengths from the driver: the new pin and the new segments (from the attach point)
  const Tgt &g = lastTgt;
  const Term &T = N.terms[bu];
  int x = termX(T, g.cand), y = termY(T, g.cand), px, py;
  long long pl;
  if (g.kind == 0) {
    px = termX(N.terms[g.idx], g.tc);
    py = termY(N.terms[g.idx], g.tc);
    pl = N.plT[g.idx];
  } else {
    const Seg &s = N.segs[g.idx];
    px = LI[s.L].vert ? s.t : min(max(x, s.a), s.b);
    py = LI[s.L].vert ? min(max(y, s.a), s.b) : s.t;
    pl = plSeg(N, g.idx, px, py);
  }
  long long len = 0;
  for (size_t i = nsB; i < N.segs.size(); i++)
    len += N.segs[i].b - N.segs[i].a;
  N.plT[bu] = pl + len;
  N.plS.resize(N.segs.size());
  for (size_t i = nsB; i < N.segs.size(); i++) {
    const Seg &s = N.segs[i];
    int ax = LI[s.L].vert ? s.t : s.a, ay = LI[s.L].vert ? s.a : s.t, bx = LI[s.L].vert ? s.t : s.b,
        by = LI[s.L].vert ? s.b : s.t;
    N.plS[i] = {pl + llabs((long long)ax - px) + llabs((long long)ay - py),
                pl + llabs((long long)bx - px) + llabs((long long)by - py)};
  }
}

void Router::pdStart(Net &N, int s0) {
  N.pd = N.drv >= 0 && N.drv == s0 && (int)N.terms.size() >= pdMin && !N.crit;
  if (N.pd) {
    N.plT.assign(N.terms.size(), 0);
    N.plS.assign(N.segs.size(), {0, 0});
  }
}

void Router::netInit(int netId) {
  Net &N = NETS[netId];
  int n = (int)N.terms.size();
  N.inTree.assign(n, 0);
  N.failedT.assign(n, 0);
  N.opens = 0;
  int s0 = 0;
  for (int i = 0; i < n; i++)
    if (N.terms[i].ioL >= 0) {
      s0 = i;
      break;
    }
  if (N.drv >= 0 && !N.crit)
    s0 = N.drv;
  N.terms[s0].chosen = N.terms[s0].ioL < 0 ? -1 : 0;
  N.inTree[s0] = 1;
  pdStart(N, s0);
}

void Router::netPick(int netId, TwigDistances &cache, int newPin) {
  Net &N = NETS[netId];
  int n = (int)N.terms.size();
  bool rescan = newPin < 0;
  if (rescan)
    cache.targets.assign(n, {});
  size_t firstSegment = rescan ? 0 : cache.segments;
  int firstPin = rescan ? 0 : newPin, endPin = rescan ? n : min(n, newPin + 1);
  int bu = -1, px = 0, py = 0;
  long long bd = LLONG_MAX;
  for (int u = 0; u < n; u++) {
    if (N.inTree[u] || N.failedT[u])
      continue;
    auto &best = cache.targets[u];
    // Earlier candidates, then pin targets, then their original indices
    // win ties in the full scan. Preserve that order on incremental updates.
    auto consider = [&](long long distance, int c, int kind, int index, int contact, int x, int y) {
      if (distance < best.distance ||
          (distance == best.distance && tie(c, kind, index, contact) <
                                        tie(best.candidate, best.kind, best.index, best.contact)))
        best = {distance, c, kind, index, contact, x, y};
    };
    const Term &T = N.terms[u];
    for (int c = 0; c < ncand(T); c++) {
      int x = termX(T, c), y = termY(T, c);
      for (int v = firstPin; v < endPin; v++)
        if (N.inTree[v]) {
          const Term &V = N.terms[v];
          for (int vc = 0; vc < ncand(V); vc++) {
            if (V.chosen >= 0 && vc != V.chosen)
              continue;
            long long d = llabs(termX(V, vc) - x) + llabs(termY(V, vc) - y);
            if (N.pd)
              d += (long long)(pdA * N.plT[v]) + pdL[0];
            consider(d, c, 0, v, vc, termX(V, vc), termY(V, vc));
          }
        }
      for (size_t si = firstSegment; si < N.segs.size(); ++si) {
        const Seg &sg = N.segs[si];
        long long d;
        int qx, qy;
        if (LI[sg.L].vert) {
          qx = sg.t;
          qy = min(max(y, sg.a), sg.b);
        } else {
          qy = sg.t;
          qx = min(max(x, sg.a), sg.b);
        }
        d = llabs(qx - x) + llabs(qy - y);
        if (N.pd)
          d += pdSegCost(N, si, x, y) + (sg.L < 2 ? pdL[sg.L] : 0);
        consider(d, c, 1, si, 0, qx, qy);
      }
    }
    if (best.distance < bd) {
      bd = best.distance;
      bu = u;
      px = best.x;
      py = best.y;
    }
  }
  cache.segments = N.segs.size();
  N.pu = bu;
  if (bu < 0)
    return;
  const Term &T = N.terms[bu];
  int x0 = px, y0 = py, x1 = px, y1 = py;
  for (int c = 0; c < ncand(T); c++) {
    x0 = min(x0, termX(T, c));
    x1 = max(x1, termX(T, c));
    y0 = min(y0, termY(T, c));
    y1 = max(y1, termY(T, c));
  }
  N.pw[0] = max(0, x0 - connMargin);
  N.pw[1] = max(0, y0 - connMargin);
  N.pw[2] = min(DIEX, x1 + connMargin);
  N.pw[3] = min(DIEY, y1 + connMargin);
}

int Router::netStep(int netId) {
  Net &N = NETS[netId];
  int u = N.pu;
  cx0 = N.pw[0];
  cy0 = N.pw[1];
  cx1 = N.pw[2];
  cy1 = N.pw[3];
  inRepair = false;
  curNet = netId;
  netTop = N.routingTop;
  beamW = 3;
  filterTg = true;
  long long gd;
  pdOn = N.pd;
  size_t nsB = N.segs.size();
  bool ok = connect(N, netId, u, N.inTree, gd);
  if (ok && pdOn)
    pdUpdate(N, u, nsB);
  pdOn = false;
  filterTg = false;
  if (ok) {
    N.inTree[u] = 1;
    // Choosing one of several root contacts invalidates the old alternatives.
    return lastTgt.kind == 0 && ncand(N.terms[lastTgt.idx]) > 1 ? -1 : u;
  }
  N.failedT[u] = 1;
  N.opens++;
  return int(N.terms.size());
}
