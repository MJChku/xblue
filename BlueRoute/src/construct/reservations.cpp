// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/constructor.hpp"
#include "brx/physical.hpp"
#include "brx/refinement.hpp"

void Router::commitPath(Net &N, int netId, const Req &r, const vector<int> &plan, const int *t) {
  auto run = [&](Seg s) {
    N.segs.push_back(s);
    OCC[s.L].add(s.t, s.a - LI[s.L].pad, s.b + LI[s.L].pad, netId);
  };
  auto jog = [&](Jog j) {
    N.wjogs.push_back(j);
    N.wjogAt.push_back(N.segs.size() - 1);
    // The tracks the jog joins carry its pad in their runs.
    jogTracks(j, [&](int tr) {
      bool joined = false;
      for (size_t i = N.segs.size(); i-- > 0 && !joined;)
        joined = runAt(N.segs[i], j.L, tr, j.a);
      if (!joined && tr != j.t1 && tr != j.t2)
        OCC[j.L].add(tr, j.a - LI[j.L].pad, j.a + LI[j.L].pad, netId);
    });
  };
  auto cut = [&](int kk, int x, int y) { addVia(N, netId, kk, x, y); };
  if (t == S.t)
    S.emit(r, plan, run, jog, cut);
  else
    Searcher::emitPlain(r, plan, t, run, cut);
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
  while (!N.wjogAt.empty() && N.wjogAt.back() >= ns) {
    Jog j = N.wjogs.back();
    N.wjogs.pop_back();
    N.wjogAt.pop_back();
    jogTracks(j, [&](int tr) {
      if (tr != j.t1 && tr != j.t2)
        OCC[j.L].del(tr, j.a - LI[j.L].pad, j.a + LI[j.L].pad, netId);
    });
  }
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
  if (N.halo && !hardNdr(netId)) {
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
          OCC[sg.L].add(t2, sg.a - P, sg.b + P, netId, true, true);
          N.haloIv.push_back({sg.L, t2, sg.a - P, sg.b + P});
        } else if (N.ndr) {
          // double spacing: claim the free stretches of the neighbouring track
          const int CH = 1000;
          for (int a = sg.a - P; a < sg.b + P; a += CH) {
            int b = min(a + CH, sg.b + P);
            if (OCC[sg.L].isFree(t2, a, b, netId)) {
              OCC[sg.L].add(t2, a, b, netId, true, true);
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
  // After the terminal reservations are gone: a halo stretch they covered
  // would otherwise stay unclaimed.
  if (hardNdr(netId))
    brx::claimNdrHalos(netId);
}
