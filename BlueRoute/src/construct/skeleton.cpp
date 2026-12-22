// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/constructor.hpp"

void Router::routeNet(int netId, bool repair) {
  Net &N = NETS[netId];
  int n = (int)N.terms.size();
  if (n < 2)
    return;
  if (repair) {
    cx0 = 0;
    cy0 = 0;
    cx1 = DIEX;
    cy1 = DIEY;
  } else {
    cx0 = max(0, N.bx0 - netMargin);
    cy0 = max(0, N.by0 - netMargin);
    cx1 = min(DIEX, N.bx1 + netMargin);
    cy1 = min(DIEY, N.by1 + netMargin);
  }
  vector<char> &inTree = N.inTree;
  pdOn = false;
  if (!repair) {
    inTree.assign(n, 0);
    // start: an IO term if any (fixed port), else term 0
    int s0 = 0;
    for (int i = 0; i < n; i++)
      if (N.terms[i].ioL >= 0) {
        s0 = i;
        break;
      }
    if (N.drv >= 0 && !N.crit)
      s0 = N.drv; // grow the tree from the driver (shorter driver-sink paths)
    pdStart(N, s0);
    pdOn = N.pd;
    Term &T0 = N.terms[s0];
    T0.chosen = T0.ioL < 0 ? -1 : 0;
    inTree[s0] = 1;
  } else
    N.opens = 0;
  int done = (int)count(inTree.begin(), inTree.end(), 1);
  vector<char> failed(n, 0);
  bool doShove = repair;
  inRepair = repair;
  curNet = netId;
  netTop = MAXL;
  beamW = repair ? repBeam : 3;
  while (done + count(failed.begin(), failed.end(), 1) < n) {
    // pick nearest unconnected term (Prim)
    int bu = -1;
    long long bd = LLONG_MAX;
    for (int u = 0; u < n; u++) {
      if (inTree[u] || failed[u])
        continue;
      const Term &T = N.terms[u];
      for (int c = 0; c < ncand(T); c++) {
        int x = termX(T, c), y = termY(T, c);
        for (int v = 0; v < n; v++)
          if (inTree[v]) {
            const Term &V = N.terms[v];
            for (int vc = 0; vc < ncand(V); vc++) {
              if (V.chosen >= 0 && vc != V.chosen)
                continue;
              long long d = llabs(termX(V, vc) - x) + llabs(termY(V, vc) - y);
              if (pdOn)
                d += (long long)(pdA * N.plT[v]) + pdL[0];
              if (d < bd) {
                bd = d;
                bu = u;
              }
            }
          }
        for (int si = 0; si < (int)N.segs.size(); si++) {
          const Seg &s = N.segs[si];
          long long d;
          if (LI[s.L].vert)
            d = llabs(x - s.t) + (y < s.a ? s.a - y : y > s.b ? y - s.b : 0);
          else
            d = llabs(y - s.t) + (x < s.a ? s.a - x : x > s.b ? x - s.b : 0);
          if (pdOn)
            d += pdSegCost(N, si, x, y) + (s.L < 2 ? pdL[s.L] : 0);
          if (d < bd) {
            bd = d;
            bu = u;
          }
        }
      }
    }
    if (bu < 0)
      break;
    long long gd;
    size_t nsB = N.segs.size();
    bool okc = connect(N, netId, bu, inTree, gd);
    if (okc && pdOn)
      pdUpdate(N, bu, nsB);
    if (!okc && doShove && !(gWorkCap > 0 && gWork > gWorkCap)) {
      // shove: open escapes at the failing pin and (if the tree is still a bare pin) at the root
      bool any = false;
      Term &T = N.terms[bu];
      for (int c = 0; c < (int)T.acc.size(); c++)
        if (openEscape(netId, T.acc[c].x, T.acc[c].y)) {
          any = true;
          break;
        }
      if (N.segs.empty())
        for (int v = 0; v < n; v++)
          if (inTree[v] && N.terms[v].ioL < 0)
            for (auto &cc : N.terms[v].acc)
              if (openEscape(netId, cc.x, cc.y)) {
                any = true;
                break;
              }
      if (any)
        okc = connect(N, netId, bu, inTree, gd);
      if (!okc)
        okc = clearCorridor(N, netId, bu, inTree);
    }
    if (okc) {
      inTree[bu] = 1;
      done++;
    } else {
      failed[bu] = 1;

      N.opens++;
    }
  }
  // the root itself was unreachable: nothing was committed, so restart from another term
  if (repair && N.segs.empty() && N.vias.empty() && done == 1 && rerootTries < 3 && n > 2) {
    int cur = -1;
    for (int i = 0; i < n; i++)
      if (inTree[i])
        cur = i;
    if (N.terms[cur].ioL < 0) {
      int nr = -1;
      for (int k = 1; k < n && nr < 0; k++) {
        int i = (cur + k) % n;
        if (N.terms[i].ioL < 0)
          nr = i;
      }
      if (nr >= 0) {
        rerootTries++;
        N.terms[cur].chosen = -1;
        inTree.assign(n, 0);
        inTree[nr] = 1;
        N.terms[nr].chosen = -1;
        N.opens = 0;
        routeNet(netId, true);
        rerootTries = 0;
        return;
      }
    }
  }
  releaseNet(netId);
}
