// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/constructor.hpp"
#include "brx/physical.hpp"

void Router::commitPath(Net &N, int netId, const Req &r, const vector<int> &plan, const int *t) {
  int k = (int)plan.size() - 1;
  for (int i = 0; i <= k; i++) {
    int L = plan[i];
    int A = i == 0 ? r.a0 : t[i - 1];
    int B = i == k ? (r.kind == 0 ? r.at : r.tt) : t[i + 1];
    Seg s{L, t[i], min(A, B), max(A, B)};
    N.segs.push_back(s);
    OCC[L].add(s.t, s.a - LI[L].pad, s.b + LI[L].pad, netId);
    if (i < k) {
      int x, y;
      Searcher::viaPt(L, t[i], t[i + 1], x, y);
      addVia(N, netId, max(L, plan[i + 1]), x, y);
    }
  }
  if (r.kind == 1) {
    int x, y;
    Searcher::viaPt(plan[k], t[k], r.tt, x, y);
    addVia(N, netId, max(plan[k], r.Lt), x, y);
  }
}

void Router::addVia(Net &N, int netId, int kk, int x, int y) {
  int c = CUT[kk].check(x, y, netId);
  if (c == 1) {
    return;
  }

  CUT[kk].add(x, y, netId);
  N.vias.push_back({kk, x, y});
}

void Router::commitTerms(Net &N, int netId, Term &T, const Tgt &g) {
  lastTgt = g;
  if (T.ioL < 0) {
    T.chosen = g.cand;
    if (T.acc[g.cand].via == 0)
      addVia(N, netId, 0, T.acc[g.cand].x, T.acc[g.cand].y);
  } else
    T.chosen = 0;
  if (g.kind == 0) {
    Term &V = N.terms[g.idx];
    if (V.chosen < 0) {
      V.chosen = g.tc;
      if (V.ioL < 0 && V.acc[g.tc].via == 0)
        addVia(N, netId, 0, V.acc[g.tc].x, V.acc[g.tc].y);
    }
  }
}

void Router::undoTo(Net &N, int netId, size_t ns, size_t nv) {
  while (N.segs.size() > ns) {
    Seg s = N.segs.back();
    N.segs.pop_back();
    OCC[s.L].del(s.t, s.a - LI[s.L].pad, s.b + LI[s.L].pad, netId);
  }
  while (N.vias.size() > nv) {
    Via v = N.vias.back();
    N.vias.pop_back();
    CUT[v.k].del(v.x, v.y, netId);
  }
}

void Router::releaseNet(int netId) {
  Net &N = NETS[netId];
  if (N.halo) {
    // coupling halo: claim the neighbouring tracks along this clock/enable net for itself
    for (; N.haloN < N.segs.size(); N.haloN++) {
      const Seg &sg = N.segs[N.haloN];
      if (sg.L < (N.ndr ? ndrMinL : haloMinL))
        continue;
      int P = LI[sg.L].pad;
      for (int d : {-1, 1}) {
        int t2 = trackStep(sg.L, sg.t, d);
        if (!onTrack(sg.L, t2))
          continue;
        if (OCC[sg.L].isFree(t2, sg.a - P, sg.b + P, netId)) {
          OCC[sg.L].add(t2, sg.a - P, sg.b + P, netId);
          N.haloIv.push_back({sg.L, t2, sg.a - P, sg.b + P});
        } else if (N.ndr) {
          // double spacing: claim the free stretches of the neighbouring track
          const int CH = 1000;
          for (int a = sg.a - P; a < sg.b + P; a += CH) {
            int b = min(a + CH, sg.b + P);
            if (OCC[sg.L].isFree(t2, a, b, netId)) {
              OCC[sg.L].add(t2, a, b, netId);
              N.haloIv.push_back({sg.L, t2, a, b});
            }
          }
        }
      }
    }
  }
  optional<bool> macrosConnected;
  for (auto &T : N.terms) {
    if (T.chosen >= 0 && !T.resv.empty()) {
      if (T.macroExit[0] >= 0) {
        if (!macrosConnected)
          macrosConnected = !N.opens && terminalsJoined(netId,N);
        if (!*macrosConnected)
          continue;
        auto [k,x,y] = T.macroExit;
        CUT[k].del(x,y,netId,true);
        T.macroExit[0] = -1;
      }
      if (T.escapeColumn >= 0) {
        auto a = T.acc.front();
        CUT[1].del(a.x, T.escapeColumn, netId, true);
        if (!a.via)
          CUT[0].del(a.x, a.y, netId, true);
        T.escapeColumn = -1;
      }
      for (auto &q : T.resv)
        OCC[q[0]].del(q[1], q[2], q[3], netId);
      T.resv.clear();
    }
  }
}
