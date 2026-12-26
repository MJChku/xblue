// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/constructor.hpp"

bool Router::connect(Net &N, int netId, int u, vector<char> &inTree, long long &bestD) {
  detGuard = true;
  detRejected = false;
  bool ok = connect1(N, netId, u, inTree, bestD);
  if (!ok && detRejected) {
    detGuard = false;
    ok = connect1(N, netId, u, inTree, bestD);
  }
  detGuard = false;
  return ok;
}

bool Router::connect1(Net &N, int netId, int u, vector<char> &inTree, long long &bestD) {
  if ((gWorkCap > 0 && gWork > gWorkCap))
    return false;
  Term &T = N.terms[u];
  vector<Tgt> tg;
  for (int c = 0; c < ncand(T); c++) {
    int x = termX(T, c), y = termY(T, c);
    for (int v = 0; v < (int)N.terms.size(); v++)
      if (inTree[v]) {
        const Term &V = N.terms[v];
        for (int vc = 0; vc < ncand(V); vc++) {
          if (V.chosen >= 0 && vc != V.chosen)
            continue;
          long long d = llabs(termX(V, vc) - x) + llabs(termY(V, vc) - y);
          tg.push_back(
              {d * 4 + c, 0, v, c, vc, (d + (pdOn ? (long long)(pdA * N.plT[v]) + pdL[0] : 0)) * 4 + c});
        }
      }
    for (int si = 0; si < (int)N.segs.size(); si++) {
      const Seg &s = N.segs[si];
      if (s.a == s.b || isApart(s))
        continue;
      long long d;
      if (LI[s.L].vert)
        d = llabs(x - s.t) + (y < s.a ? s.a - y : y > s.b ? y - s.b : 0);
      else
        d = llabs(y - s.t) + (x < s.a ? s.a - x : x > s.b ? x - s.b : 0);
      long long pl = pdOn ? pdSegCost(N, si, x, y) + (s.L < 2 ? pdL[s.L] : 0) : 0;
      tg.push_back({d * 4 + c, 1, si, c, 0, (d + pl) * 4 + c});
    }
  }
  sort(tg.begin(), tg.end(), [](const Tgt &a, const Tgt &b) { return a.sk < b.sk; });
  if (filterTg) {
    // connection-level scheduling: only targets inside the window, and the pin itself must be inside
    size_t w = 0;
    for (size_t i = 0; i < tg.size(); i++) {
      const Tgt &g = tg[i];
      int sx = termX(T, g.cand), sy = termY(T, g.cand);
      if (sx < cx0 || sx > cx1 || sy < cy0 || sy > cy1)
        continue;
      int ex, ey;
      if (g.kind == 0) {
        ex = termX(N.terms[g.idx], g.tc);
        ey = termY(N.terms[g.idx], g.tc);
      } else {
        const Seg &sg = N.segs[g.idx];
        if (LI[sg.L].vert) {
          ex = sg.t;
          ey = min(max(sy, sg.a), sg.b);
        } else {
          ey = sg.t;
          ex = min(max(sx, sg.a), sg.b);
        }
      }
      if (ex < cx0 || ex > cx1 || ey < cy0 || ey > cy1)
        continue;
      tg[w++] = g;
    }
    tg.resize(w);
  }
  size_t ns0 = N.segs.size(), nv0 = N.vias.size();
  auto detourOk = [&](const Tgt &g) {
    if (!gClk) {
      if (!detGuard)
        return true;
      long long len = 0;
      for (size_t i = ns0; i < N.segs.size(); i++)
        len += N.segs[i].b - N.segs[i].a;
      long long d = g.d / 4;
      if (len > (long long)(d * detF) + detAdd) {
        undoTo(N, netId, ns0, nv0);
        detRejected = true;
        return false;
      }
      return true;
    }
    if (inRepair && !detGuard)
      return true; // repair fallback: a clock/enable net takes any path over an open
    long long len = 0;
    for (size_t i = ns0; i < N.segs.size(); i++)
      len += N.segs[i].b - N.segs[i].a;
    long long d = g.d / 4;
    int nv = (int)(N.vias.size() - nv0);
    if (len > d * clkDetour / 100 + DU(4000) || nv > clkMaxVia) {
      undoTo(N, netId, ns0, nv0);
      if (inRepair)
        detRejected = true;
      return false;
    }
    return true;
  };
  // stage 1: patterns, narrow then wider
  static const int Ws[2] = {1200, 6000};
  spent = 0;
  spendCap = patBudget;
  for (int wi = 0; wi < 2; wi++) {
    for (size_t ti = 0; ti < tg.size() && (int)ti < (wi == 0 ? 3 : 6); ti++) {
      Req r;
      makeReq(N, netId, T, tg[ti], Ws[wi], 2 * Ws[wi] + 4000, r);
      if (tryPlans(N, netId, r, wi == 0 ? 6 : 10, wi == 0 ? 400 : budget2, 8)) {
        if (!detourOk(tg[ti]))
          continue;
        commitTerms(N, netId, T, tg[ti]);

        bestD = tg[ti].d;
        return true;
      }
    }
  }
  if (inRepair)
    for (size_t ti = 0; ti < tg.size() && ti < 3; ti++) {
      Req r;
      makeReq(N, netId, T, tg[ti], 3000, 20000, r);
      if (lineSearch(N, netId, r)) {
        commitTerms(N, netId, T, tg[ti]);

        bestD = tg[ti].d;
        return true;
      }
    }
  if (gClk && !inRepair)
    return false;
  // stage 2: line probe with jogs

  spent = 0;
  spendCap = probeBudget;
  for (size_t ti = 0; ti < tg.size() && (int)ti < (inRepair ? repTg : 4); ti++) {
    Req r;
    makeReq(N, netId, T, tg[ti], 3000, 20000, r);
    if (probe(N, netId, r) && detourOk(tg[ti])) {
      commitTerms(N, netId, T, tg[ti]);

      bestD = tg[ti].d;
      return true;
    }
    // backwards: from the tree (or the target pin) towards the new pin
    if (T.ioL < 0) {
      Req b = r;
      if (r.kind == 0) {
        b.L0 = r.Lt;
        b.t0 = r.tt;
        b.a0 = r.at;
      } else {
        b.L0 = r.Lt;
        b.t0 = r.tt;
        b.a0 = LI[r.Lt].vert ? r.ey : r.ex;
      }
      b.sx = r.ex;
      b.sy = r.ey;
      b.kind = 0;
      b.Lt = r.L0;
      b.tt = r.t0;
      b.at = r.a0;
      b.ex = r.sx;
      b.ey = r.sy;
      b.sa = b.sb = 0;
      if (probe(N, netId, b) && detourOk(tg[ti])) {
        commitTerms(N, netId, T, tg[ti]);

        bestD = tg[ti].d;
        return true;
      }
    }
  }
  // stage 2b: bidirectional line search
  if (inRepair)
    for (size_t ti = 0; ti < tg.size() && ti < 3; ti++) {
      Req r;
      makeReq(N, netId, T, tg[ti], 3000, 20000, r);
      if (lineSearch(N, netId, r)) {
        commitTerms(N, netId, T, tg[ti]);

        bestD = tg[ti].d;
        return true;
      }
    }
  // stage 3 (repair only): two hops through an upper-layer waypoint near the pin
  if (inRepair && T.ioL < 0)
    for (size_t ti = 0; ti < tg.size() && ti < 3; ti++)
      if (twoHop(N, netId, T, tg[ti]) && detourOk(tg[ti])) {
        commitTerms(N, netId, T, tg[ti]);

        bestD = tg[ti].d;
        return true;
      }
  return false;
}
