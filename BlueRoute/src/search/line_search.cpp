// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/constructor.hpp"

bool Router::lineSearch(Net &N, int netId, const Req &r) {

  Req wr = r;
  setWindow(wr, lsWin);
  vector<LLine> side[2];
  // per side: (L,t) -> line indices
  unordered_map<long long, vector<int>> idx[2];
  auto key = [](int L, int t) { return ((long long)L << 40) ^ (long long)(unsigned)t; };
  auto winLo = [&](int L) { return LI[L].vert ? wr.wy0 : wr.wx0; };
  auto winHi = [&](int L) { return LI[L].vert ? wr.wy1 : wr.wx1; };
  auto mkLine = [&](int s, int L, int t, int a, int par, int lev, LLine &out) -> bool {
    if (!onTrack(L, t))
      return false;
    int rlo, rhi;
    int wl = min(winLo(L), a), wh = max(winHi(L), a);
    if (!OCC[L].reach(t, a, LI[L].pad, netId, wl, wh, rlo, rhi))
      return false;
    out = LLine{L, t, rlo, rhi, a, par, lev};
    return true;
  };
  // other side's anchor for ordering
  int ax[2] = {r.sx, r.ex}, ay[2] = {r.sy, r.ey};
  // roots
  {
    LLine l;
    if (mkLine(0, r.L0, r.t0, r.a0, -1, 0, l))
      side[0].push_back(l);
    if (r.kind == 0) {
      if (mkLine(1, r.Lt, r.tt, r.at, -1, 0, l))
        side[1].push_back(l);
    } else {
      side[1].push_back(LLine{r.Lt, r.tt, r.sa, r.sb, INT_MIN, -1, 0});
    }
  }
  if (side[0].empty() || side[1].empty())
    return false;
  for (int s = 0; s < 2; s++)
    idx[s][key(side[s][0].L, side[s][0].t)].push_back(0);
  // meeting test of line i of side s against the other side
  struct Meet {
    int s0, s1;
    int x, y;
    int kind;
  }; // kind 0: via crossing, 1: collinear
  auto meetAll = [&](int s, int i, vector<Meet> &ms) {
    ms.clear();
    const LLine &X = side[s][i];
    int o = 1 - s;
    auto it = idx[o].find(key(X.L, X.t));
    if (it != idx[o].end())
      for (int j : it->second) {
        const LLine &Y = side[o][j];
        int lo = max(X.lo, Y.lo), hi = min(X.hi, Y.hi);
        if (lo > hi)
          continue;
        int p = min(max(X.a == INT_MIN ? lo : X.a, lo), hi);
        int x, y;
        if (LI[X.L].vert) {
          x = X.t;
          y = p;
        } else {
          x = p;
          y = X.t;
        }
        ms.push_back(Meet{s == 0 ? i : j, s == 0 ? j : i, x, y, 1});
      }
    for (int Ln : {X.L - 1, X.L + 1}) {
      if (Ln < 0 || Ln > netTop)
        continue;
      int kk = max(X.L, Ln);
      for (int j = 0; j < (int)side[o].size(); j++) {
        const LLine &Y = side[o][j];
        if (Y.L != Ln)
          continue;
        if (Y.t < X.lo || Y.t > X.hi || X.t < Y.lo || X.t > Y.hi)
          continue;
        int x, y;
        Searcher::viaPt(X.L, X.t, Y.t, x, y);
        if (CUT[kk].check(x, y, netId) < 0)
          continue;
        ms.push_back(Meet{s == 0 ? i : j, s == 0 ? j : i, x, y, 0});
        if (ms.size() > 8)
          return;
      }
    }
  };
  auto assemble = [&](const Meet &m) -> bool {
    size_t ns = N.segs.size(), nv = N.vias.size();
    bool ok = true;
    auto addV = [&](int kk, int x, int y) {
      int c = CUT[kk].check(x, y, netId);
      if (c < 0) {
        ok = false;
        return;
      }
      if (c == 0) {
        CUT[kk].add(x, y, netId);
        N.vias.push_back({kk, x, y});
      }
    };
    auto chain = [&](int s, int i, int mx, int my) {
      int ex = mx, ey = my;
      int cur = i;
      while (cur >= 0 && ok) {
        const LLine &X = side[s][cur];
        int exitA = LI[X.L].vert ? ey : ex;
        if (X.a != INT_MIN) {
          Seg sg{X.L, X.t, min(X.a, exitA), max(X.a, exitA)};
          N.segs.push_back(sg);
          OCC[X.L].add(sg.t, sg.a - LI[X.L].pad, sg.b + LI[X.L].pad, netId);
        }
        if (X.par >= 0) {
          const LLine &P = side[s][X.par];
          int x, y;
          Searcher::viaPt(P.L, P.t, X.t, x, y);
          addV(max(P.L, X.L), x, y);
          ex = x;
          ey = y;
        }
        cur = X.par;
      }
    };
    const LLine &A = side[0][m.s0], &B = side[1][m.s1];
    if (m.kind == 0)
      addV(max(A.L, B.L), m.x, m.y);
    if (ok)
      chain(0, m.s0, m.x, m.y);
    if (ok)
      chain(1, m.s1, m.x, m.y);
    if (!ok) {
      undoTo(N, netId, ns, nv);
      return false;
    }
    return true;
  };
  // wirelength of a meet's path (without committing it): a path far longer than the
  // connection (a detour across the window) is kept only as a fallback
  auto chainLen = [&](int s, int i, int mx, int my) -> long long {
    long long len = 0;
    int ex = mx, ey = my;
    for (int cur = i; cur >= 0;) {
      const LLine &X = side[s][cur];
      int exitA = LI[X.L].vert ? ey : ex;
      if (X.a != INT_MIN)
        len += llabs((long long)X.a - exitA);
      if (X.par >= 0) {
        Searcher::viaPt(side[s][X.par].L, side[s][X.par].t, X.t, ex, ey);
      }
      cur = X.par;
    }
    return len;
  };
  long long dist0 = llabs((long long)r.sx - r.ex) + llabs((long long)r.sy - r.ey);
  long long lenLim = lsDetF > 0 ? (long long)(dist0 * lsDetF) + lsDetAdd : LLONG_MAX;
  Meet bestOver{-1, -1, 0, 0, 0};
  long long bestOverLen = LLONG_MAX;
  vector<Meet> ms;
  auto tryLine = [&](int s, int i) -> bool {
    meetAll(s, i, ms);
    for (auto &m : ms) {
      if (lenLim != LLONG_MAX) {
        long long L = chainLen(0, m.s0, m.x, m.y) + chainLen(1, m.s1, m.x, m.y);
        if (L > lenLim) {
          if (L < bestOverLen) {
            bestOverLen = L;
            bestOver = m;
          }
          continue;
        }
      }
      if (assemble(m))
        return true;
    }
    return false;
  };
  bool found = tryLine(0, 0);
  int levStart[2] = {0, 0};
  for (int round = 0; round < 2 * lsLev && !found && !(gWorkCap > 0 && gWork > gWorkCap); round++) {
    int s = (side[0].size() <= side[1].size()) ? 0 : 1;
    if (round < 2)
      s = round; // expand both roots first
    int o = 1 - s;
    int b = levStart[s], e = (int)side[s].size();
    if (b >= e) {
      s = o;
      o = 1 - s;
      b = levStart[s];
      e = (int)side[s].size();
      if (b >= e)
        break;
    }
    levStart[s] = e;
    struct Cand {
      long long sc;
      LLine l;
    };
    vector<Cand> cands;
    for (int i = b; i < e; i++) {
      if (overWork())
        break;
      const LLine X = side[s][i];
      for (int Ln : {X.L - 1, X.L + 1}) {
        if (Ln < 0 || Ln > netTop)
          continue;
        if (Ln == 0 && X.lev >= 1 && !(s == 0 && r.L0 == 0) && !(s == 1 && r.Lt == 0))
          continue;
        int a0 = trackCeil(Ln, X.lo), a1 = trackFloor(Ln, X.hi);
        if (a0 > a1 || !onTrack(Ln, a0) || !onTrack(Ln, a1))
          continue;
        int ntr = TIX[Ln][a1] - TIX[Ln][a0] + 1;
        int stride = max(1, ntr / lsEsc);
        int kk = max(X.L, Ln);
        int pAlong = LI[X.L].vert ? ay[o] : ax[o];
        int pc = min(max(trackFloor(Ln, pAlong), a0), a1);
        vector<int> es;
        for (int i = TIX[Ln][a0]; i <= TIX[Ln][a1]; i += stride)
          es.push_back(TRK[Ln][i]);
        for (int d = -3; d <= 3; d++)
          es.push_back(trackStep(Ln, pc, d));
        es.push_back(a1);
        sort(es.begin(), es.end());
        es.erase(unique(es.begin(), es.end()), es.end());
        for (int ev : es) {
          if (ev < a0 || ev > a1)
            continue;
          if (X.a != INT_MIN && ev == X.a && X.par >= 0)
            continue;
          auto it = idx[s].find(key(Ln, ev));
          bool cov = false;
          if (it != idx[s].end())
            for (int j : it->second)
              if (side[s][j].lo <= X.t && X.t <= side[s][j].hi) {
                cov = true;
                break;
              }
          if (cov)
            continue;
          int x, y;
          Searcher::viaPt(X.L, X.t, ev, x, y);
          if (CUT[kk].check(x, y, netId) < 0)
            continue;
          // keep clear of this chain's own vias on the same cut layer
          bool selfBad = false;
          for (int q = i; q >= 0 && !selfBad; q = side[s][q].par) {
            const LLine &Q = side[s][q];
            if (Q.par < 0)
              break;
            const LLine &QP = side[s][Q.par];
            if (max(Q.L, QP.L) != kk)
              continue;
            int qx, qy;
            Searcher::viaPt(QP.L, QP.t, Q.t, qx, qy);
            if (CUT[kk].conflict1({qx, qy, 0}, x, y))
              selfBad = true;
          }
          if (selfBad)
            continue;
          LLine nl;
          if (!mkLine(s, Ln, ev, X.t, i, X.lev + 1, nl))
            continue;
          int ox = ax[o], oy = ay[o];
          long long d;
          if (LI[Ln].vert)
            d = llabs(ox - ev) + (oy < nl.lo ? nl.lo - oy : oy > nl.hi ? oy - nl.hi : 0);
          else
            d = llabs(oy - ev) + (ox < nl.lo ? nl.lo - ox : ox > nl.hi ? ox - nl.hi : 0);
          d += (MAXL - Ln) * 200;
          cands.push_back({d, nl});
        }
      }
    }
    sort(cands.begin(), cands.end(), [](const Cand &a, const Cand &b) { return a.sc < b.sc; });
    int added = 0;
    for (auto &c : cands) {
      if (added >= lsCap)
        break;
      if (overWork())
        break;
      auto it = idx[s].find(key(c.l.L, c.l.t));
      bool cov = false;
      if (it != idx[s].end())
        for (int j : it->second)
          if (side[s][j].lo <= c.l.a && c.l.a <= side[s][j].hi) {
            cov = true;
            break;
          }
      if (cov)
        continue;
      side[s].push_back(c.l);
      int ni = (int)side[s].size() - 1;
      idx[s][key(c.l.L, c.l.t)].push_back(ni);
      added++;
      if (tryLine(s, ni)) {
        found = true;
        break;
      }
    }
  }
  if (!found && bestOver.s0 >= 0) {
    found = assemble(bestOver);
  }
  if (!found && inRepair && lsDepth < lsBreak) {
    // cage break: one side is trapped; push the wires that cap its lines' ends and search again
    struct Boost {
      int &a, &b, oa, ob;
      Boost(int &x, int &y, int nx, int ny) : a(x), b(y), oa(x), ob(y) {
        a = nx;
        b = ny;
      }
      ~Boost() {
        a = oa;
        b = ob;
      }
    } boost(crStep, crDepthAdd, cbStep, cbDepth);
    for (int sd = 0; sd < 2; sd++) {
      if ((int)side[sd].size() >= 80)
        continue;
      int o = 1 - sd;
      vector<pair<long long, int>> ord;
      for (int i = 0; i < (int)side[sd].size(); i++) {
        const LLine &X = side[sd][i];
        long long d = LI[X.L].vert ? llabs(ax[o] - X.t) + llabs(ay[o] - (X.lo + X.hi) / 2)
                                   : llabs(ay[o] - X.t) + llabs(ax[o] - (X.lo + X.hi) / 2);
        ord.push_back({d, i});
      }
      sort(ord.begin(), ord.end());
      int tries = 0, okc = 0;
      for (auto &pr : ord) {
        if (tries >= 8 || okc >= 2)
          break;
        const LLine X = side[sd][pr.second];
        if (X.a == INT_MIN)
          continue;
        int P = LI[X.L].pad, S = LI[X.L].S;
        int wl = winLo(X.L), wh = winHi(X.L);
        int targ = LI[X.L].vert ? ay[o] : ax[o];
        for (int dir : {targ >= X.hi ? 1 : -1, targ >= X.hi ? -1 : 1}) {
          int lo, hi;
          if (dir > 0) {
            if (X.hi >= wh)
              continue;
            lo = X.hi + P;
            hi = X.hi + P + S + lsBreakLen;
          } else {
            if (X.lo <= wl)
              continue;
            hi = X.lo - P;
            lo = X.lo - P - S - lsBreakLen;
          }
          vector<Iv> cs;
          OCC[X.L].conflicts(X.t, lo, hi, netId, cs);
          bool movable = !cs.empty() && cs.size() <= 3;
          for (auto &iv : cs)
            if (iv.net < 0)
              movable = false;
          if (!movable)
            continue;
          tries++;
          if (clearRegion(netId, X.L, X.t, lo, hi)) {
            okc++;
            break;
          }
        }
      }
      // landing clearance: make room on a crossing track for a via off one of the trapped lines
      for (auto &pr : ord) {
        if (okc >= 2 || tries >= 24)
          break;
        const LLine X = side[sd][pr.second];
        if (X.a == INT_MIN)
          continue;
        for (int Ln : {X.L + 1, X.L - 1}) {
          if (Ln < 0 || Ln > netTop || okc >= 2 || tries >= 24)
            continue;
          if (Ln == 0 && X.L != 1)
            continue;
          int P2 = LI[Ln].pad;
          int a0 = trackCeil(Ln, X.lo), a1 = trackFloor(Ln, X.hi);
          for (int ev = a0; ev <= a1 && ev > INT_MIN / 2 && okc < 2 && tries < 24;
               ev = trackStep(Ln, ev, 1)) {
            int rl, rh;
            if (OCC[Ln].reach(ev, X.t, P2, netId, X.t - P2, X.t + P2, rl, rh))
              continue; // landing already free
            int x, y;
            Searcher::viaPt(X.L, X.t, ev, x, y);
            if (CUT[max(X.L, Ln)].check(x, y, netId) < 0)
              continue;
            vector<Iv> cs;
            OCC[Ln].conflicts(ev, X.t - P2, X.t + P2, netId, cs);
            bool movable = !cs.empty() && cs.size() <= 2;
            for (auto &iv : cs)
              if (iv.net < 0)
                movable = false;
            if (!movable)
              continue;
            tries++;
            if (clearRegion(netId, Ln, ev, X.t - P2, X.t + P2)) {
              okc++;
            }
          }
        }
      }
      if (okc) {
        lsDepth++;
        bool ok2 = lineSearch(N, netId, r);
        lsDepth--;
        return ok2;
      }
    }
  }
  if (!found)
    return false;

  return true;
}
