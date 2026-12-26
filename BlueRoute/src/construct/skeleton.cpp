// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/constructor.hpp"
#include "brx/physical.hpp"

// Runs of a component whose terminals are all outside the tree, with a
// cell pin among them: a repair attaching there stays apart from the tree.
// A port or macro pin may join its metal only when its landing is attached
// after construction. With one in the tree nothing is known apart; a
// component is apart only by a cell pin's terminal.
bool repairApart = false;
vector<array<int, 4>> apartRuns(int id, const Net &N, const vector<char> &inTree) {
  vector<array<int, 4>> apart;
  int n = N.terms.size();
  auto cell = [&](int u) { return N.terms[u].ioL < 0 && !N.terms[u].macroPort; };
  for (int u = 0; u < n; ++u)
    if (inTree[u] && !cell(u))
      return apart;
  if (N.segs.empty())
    return apart;
  auto groups = terminalGroups(id, N);
  set<int> tree, other;
  for (int u = 0; u < n; ++u)
    (inTree[u] || !cell(u) ? tree : other).insert(groups[u]);
  vector<ComponentRun> runs;
  for (auto &r : componentRuns(id, N))
    if (other.count(r.group) && !tree.count(r.group))
      runs.push_back(r);
  if (!runs.empty())
    for (const Seg &s : N.segs)
      if (any_of(runs.begin(), runs.end(), [&](const ComponentRun &r) {
            return r.run.L == s.L && r.run.t == s.t && r.run.a <= s.a && s.b <= r.run.b;
          }))
        apart.push_back({s.L, s.t, s.a, s.b});
  sort(apart.begin(), apart.end());
  return apart;
}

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
  apart.clear();
  if (repair && repairApart)
    apart = apartRuns(netId, N, inTree);
  int done = (int)count(inTree.begin(), inTree.end(), 1);
  vector<char> failed(n, 0);
  bool doShove = repair;
  inRepair = repair;
  curNet = netId;
  gNdrTracks = hardNdr(netId) ? ndrTracks[ndrClass[netId]] : 1;
  netTop = N.routingTop;
  beamW = repair ? repBeam : 3;
  vector<long long> nearest(n, LLONG_MAX);
  int failures = 0, newTerminal = -1;
  size_t newSegments = 0;
  while (done + failures < n) {
    // pick nearest unconnected term (Prim)
    bool rescan = repair || newTerminal < 0;
    int firstPin = rescan ? 0 : newTerminal, endPin = rescan ? n : min(n, newTerminal + 1);
    int bu = -1;
    long long bd = LLONG_MAX;
    for (int u = 0; u < n; u++) {
      if (inTree[u] || failed[u])
        continue;
      const Term &T = N.terms[u];
      if (rescan)
        nearest[u] = LLONG_MAX;
      for (int c = 0; c < ncand(T); c++) {
        int x = termX(T, c), y = termY(T, c);
        for (int v = firstPin; v < endPin; ++v)
          if (inTree[v]) {
            const Term &V = N.terms[v];
            for (int vc = 0; vc < ncand(V); vc++) {
              if (V.chosen >= 0 && vc != V.chosen)
                continue;
              long long d = llabs(termX(V, vc) - x) + llabs(termY(V, vc) - y);
              if (pdOn)
                d += (long long)(pdA * N.plT[v]) + pdL[0];
              nearest[u] = min(nearest[u], d);
            }
          }
        for (size_t si = repair ? 0 : newSegments; si < N.segs.size(); ++si) {
          const Seg &s = N.segs[si];
          if (isApart(s))
            continue;
          long long d;
          if (LI[s.L].vert)
            d = llabs(x - s.t) + (y < s.a ? s.a - y : y > s.b ? y - s.b : 0);
          else
            d = llabs(y - s.t) + (x < s.a ? s.a - x : x > s.b ? x - s.b : 0);
          if (pdOn)
            d += pdSegCost(N, si, x, y) + (s.L < 2 ? pdL[s.L] : 0);
          nearest[u] = min(nearest[u], d);
        }
      }
      if (nearest[u] < bd) {
        bd = nearest[u];
        bu = u;
      }
    }
    if (bu < 0)
      break;
    long long gd;
    size_t nsB = N.segs.size();
    newSegments = nsB;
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
      newTerminal = bu;
      // A root with several permitted contacts loses the alternatives
      // after its first attachment. Recompute if that changed a distance.
      if (lastTgt.kind == 0 && ncand(N.terms[lastTgt.idx]) > 1) {
        newTerminal = -1;
        newSegments = 0;
      }
      inTree[bu] = 1;
      done++;
    } else {
      newTerminal = n;
      ++failures;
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
  apart.clear();
  releaseNet(netId);
}
