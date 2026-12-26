// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/constructor.hpp"

void Router::makeReq(Net &N, int netId, const Term &T, const Tgt &g, int W, int M, Req &r) {
  r.net = netId;
  W = DU(W); // M stays in calibration units: setWindow scales it
  int c = g.cand;
  if (T.ioL >= 0) {
    r.L0 = T.ioL;
    r.t0 = T.iot;
    r.a0 = T.ioa;
  } else {
    r.L0 = 0;
    r.t0 = T.acc[c].x;
    r.a0 = T.acc[c].y;
  }
  r.sx = termX(T, c);
  r.sy = termY(T, c);
  if (g.kind == 0) {
    const Term &V = N.terms[g.idx];
    r.kind = 0;
    if (V.ioL >= 0) {
      r.Lt = V.ioL;
      r.tt = V.iot;
      r.at = V.ioa;
    } else {
      r.Lt = 0;
      r.tt = V.acc[g.tc].x;
      r.at = V.acc[g.tc].y;
    }
    r.ex = termX(V, g.tc);
    r.ey = termY(V, g.tc);
    r.sa = r.sb = 0;
  } else {
    const Seg &s = N.segs[g.idx];
    r.kind = 1;
    r.Lt = s.L;
    r.tt = s.t;
    r.sa = s.a;
    r.sb = s.b;
    if (LI[s.L].vert) {
      r.ex = s.t;
      r.ey = min(max(r.sy, s.a), s.b);
    } else {
      r.ey = s.t;
      r.ex = min(max(r.sx, s.a), s.b);
    }
    r.at = 0;
  }
  r.W = W;
  setWindow(r, M);
  r.gH = r.gV = INT_MIN;
  if (!gClk) {
    r.gH = guideRow(netId, r.sx, r.sy, r.ex, r.ey);
    r.gV = guideCol(netId, r.sx, r.sy, r.ex, r.ey);
    if (r.gH != INT_MIN) {
      r.wy0 = max(min(r.wy0, r.gH - DU(2000)), max(0, cy0));
      r.wy1 = min(max(r.wy1, r.gH + DU(2000)), min(DIEY, cy1));
    }
    if (r.gV != INT_MIN) {
      r.wx0 = max(min(r.wx0, r.gV - DU(2000)), max(0, cx0));
      r.wx1 = min(max(r.wx1, r.gV + DU(2000)), min(DIEX, cx1));
    }
  }
}

void Router::setWindow(Req &r, int M) {
  M = DU(M);
  r.wx0 = max(400, min(r.sx, r.ex) - M);
  r.wx1 = min(DIEX - 400, max(r.sx, r.ex) + M);
  r.wy0 = max(400, min(r.sy, r.ey) - M);
  r.wy1 = min(DIEY - 400, max(r.sy, r.ey) + M);
  // IO ports sit at the die edge
  r.wx0 = min(r.wx0, min(r.sx, r.ex) - 200);
  r.wx1 = max(r.wx1, max(r.sx, r.ex) + 200);
  r.wy0 = min(r.wy0, min(r.sy, r.ey) - 200);
  r.wy1 = max(r.wy1, max(r.sy, r.ey) + 200);
  r.wx0 = max(r.wx0, 0);
  r.wy0 = max(r.wy0, 0);
  r.wx1 = min(r.wx1, DIEX);
  r.wy1 = min(r.wy1, DIEY);
  r.wx0 = max(r.wx0, cx0);
  r.wy0 = max(r.wy0, cy0);
  r.wx1 = min(r.wx1, cx1);
  r.wy1 = min(r.wy1, cy1);
}

// Commit the found path unless its jogs, with the net's earlier jogs, would
// be wide metal or leave a narrow slot where they lie (jogWiresClear): undo
// it, and the caller tries its next candidate.
bool Router::commitJogged(Net &N, int netId, const Req &r, const vector<int> &plan) {
  size_t ns = N.segs.size(), nv = N.vias.size(), nj = N.wjogs.size();
  commitPath(N, netId, r, plan, S.t);
  if (N.wjogs.size() == nj || jogWiresClear(N.wjogs, nj))
    return true;
  undoTo(N, netId, ns, nv);
  return false;
}

bool Router::tryPlans(Net &N, int netId, Req &r, int maxPlans, long long bud, int maxK) {
  long long dist = llabs(r.sx - r.ex) + llabs(r.sy - r.ey);
  const auto &plans = layerPlans(r.L0, r.kind, r.Lt, dist);
  if (gClk)
    maxK = max(maxK, 10);
  const auto query = Searcher::newQuery();
  int np = 0;
  for (auto &plan : plans) {
    if ((int)plan.size() - 1 > maxK)
      continue;
    if (netTop < MAXL && *max_element(plan.begin(), plan.end()) > netTop)
      continue;
    if (np++ >= maxPlans)
      break;
    if (spent > spendCap)
      return false;
    bool ok1 = S.run(r, plan, bud, query);
    spent += S.nodes;
    if (ok1 && commitJogged(N, netId, r, plan))
      return true;
    if (r.kind == 0) {
      Req rr = r;
      rr.L0 = r.Lt;
      rr.t0 = r.tt;
      rr.a0 = r.at;
      rr.sx = r.ex;
      rr.sy = r.ey;
      rr.Lt = r.L0;
      rr.tt = r.t0;
      rr.at = r.a0;
      rr.ex = r.sx;
      rr.ey = r.sy;
      vector<int> rp(plan.rbegin(), plan.rend());
      bool ok2 = S.run(rr, rp, bud, query);
      spent += S.nodes;
      if (ok2 && commitJogged(N, netId, rr, rp))
        return true;
    }
  }
  return false;
}

bool Router::twoHop(Net &N, int netId, const Term &T, const Tgt &g) {
  if ((gWorkCap > 0 && gWork > gWorkCap))
    return false;
  Req r;
  makeReq(N, netId, T, g, 6000, 20000, r);
  struct WP {
    long long sc;
    int L, t, a;
  };
  vector<WP> wps;
  int px = r.sx, py = r.sy;
  for (int Lw = 2; Lw <= min(4, MAXL); Lw++) {
    bool v = LI[Lw].vert;
    int perp = v ? px : py, along = v ? py : px;
    int targA = v ? r.ey : r.ex;
    int base = trackFloor(Lw, perp);
    for (int d = -hopTr; d <= hopTr; d++) {
      int tt = trackStep(Lw, base, d);
      if (!onTrack(Lw, tt))
        continue;
      for (int da : {0, -HOPDA, HOPDA, -2 * HOPDA, 2 * HOPDA}) {
        int a = along + DU(da);
        int rlo, rhi;
        if (!OCC[Lw].reach(tt, a, LI[Lw].pad, netId, 0, v ? DIEY : DIEX, rlo, rhi))
          continue;
        long long want = llabs(targA - a);
        long long got = targA >= a ? min<long long>(rhi - a, want) : min<long long>(a - rlo, want);
        long long sc = (want - got) * 2 + llabs(tt - perp) + llabs(da) + (4 - Lw) * DU(500);
        wps.push_back({sc, Lw, tt, a});
      }
    }
  }
  sort(wps.begin(), wps.end(), [](const WP &a, const WP &b) { return a.sc < b.sc; });
  int tries = 0;
  for (auto &w : wps) {
    if (tries++ >= hopK)
      break;
    size_t ns = N.segs.size(), nv = N.vias.size();
    Req r1 = r;
    r1.kind = 0;
    r1.Lt = w.L;
    r1.tt = w.t;
    r1.at = w.a;
    r1.ex = LI[w.L].vert ? w.t : w.a;
    r1.ey = LI[w.L].vert ? w.a : w.t;
    r1.sa = r1.sb = 0;
    r1.W = DU(2000);
    setWindow(r1, 3000);
    spent = 0;
    spendCap = patBudget;
    if (!tryPlans(N, netId, r1, 10, budget2, 8)) {
      continue;
    }

    Req r2 = r;
    r2.L0 = w.L;
    r2.t0 = w.t;
    r2.a0 = w.a;
    r2.sx = r1.ex;
    r2.sy = r1.ey;
    r2.W = DU(6000);
    setWindow(r2, 20000);
    spent = 0;
    spendCap = patBudget;
    if (tryPlans(N, netId, r2, 10, budget2, 8) || probe(N, netId, r2))
      return true;
    if (lastBestRem < DU(4000) && r.kind == 0 && r.Lt == 0 && openEscape(netId, r.tt, r.at)) {

      spent = 0;
      spendCap = patBudget;
      if (tryPlans(N, netId, r2, 10, budget2, 8) || probe(N, netId, r2))
        return true;
    }
    undoTo(N, netId, ns, nv);
  }
  return false;
}
