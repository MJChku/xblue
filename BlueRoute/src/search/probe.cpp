// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/constructor.hpp"

void Router::probeCands(int netId, const Req &r0, const Req &wr, const vector<PFrame> &st, int L, int t,
                        int A, int step, vector<PCand> &out) {
  out.clear();
  bool vert = LI[L].vert;
  int rlo, rhi;
  int wlo = vert ? wr.wy0 : wr.wx0, whi = vert ? wr.wy1 : wr.wx1;
  if (!OCC[L].reach(t, A, LI[L].pad, netId, min(wlo, A), max(whi, A), rlo, rhi))
    return;
  int idealE = vert ? r0.ey : r0.ex;
  for (int Ln : {L + 1, L - 1}) {
    if (Ln < 0 || Ln > netTop)
      continue;
    if (Ln < 1 && L != 1)
      continue;
    int ce = min(max(idealE, rlo), rhi);
    int base = trackFloor(Ln, ce);
    vector<int> cand;
    for (int d = -10; d <= 10; d++)
      cand.push_back(trackStep(Ln, base, d));
    for (int d = 0; d < 4; d++) {
      cand.push_back(trackStep(Ln, trackCeil(Ln, rlo), d));
      cand.push_back(trackStep(Ln, trackFloor(Ln, rhi), -d));
    }
    {
      int a0 = trackCeil(Ln, rlo), a1 = trackFloor(Ln, rhi);
      if (onTrack(Ln, a0) && onTrack(Ln, a1) && a0 <= a1) {
        int i0 = TIX[Ln][a0], i1 = TIX[Ln][a1];
        int stride = max(1, (i1 - i0 + 1) / 48);
        for (int i = i0; i <= i1; i += stride)
          cand.push_back(TRK[Ln][i]);
      }
    }
    sort(cand.begin(), cand.end());
    cand.erase(unique(cand.begin(), cand.end()), cand.end());
    int targC = LI[Ln].vert ? r0.ey : r0.ex;
    for (int e : cand) {
      if (e < rlo || e > rhi || !onTrack(Ln, e))
        continue;
      if (step > 0 && e == A && Ln <= L)
        continue;
      bool seen = false;
      for (auto &f : st)
        if ((f.L == Ln && f.t == e)) {
          seen = true;
          break;
        }
      if (seen)
        continue;
      int x, y;
      Searcher::viaPt(L, t, e, x, y);
      int kk = max(L, Ln);
      bool cutBad = CUT[kk].check(x, y, netId) < 0;
      if (!cutBad)
        for (auto &f : st)
          if (f.hasVia && f.via.k == kk && CUT[kk].conflict1({f.via.x, f.via.y, 0}, x, y))
            cutBad = true;
      if (cutBad)
        continue;
      int rl, rh;
      bool nv = LI[Ln].vert;
      int nlo = nv ? wr.wy0 : wr.wx0, nhi = nv ? wr.wy1 : wr.wx1;
      if (!OCC[Ln].reach(e, t, LI[Ln].pad, netId, min(nlo, t), max(nhi, t), rl, rh))
        continue;
      int a2 = min(max(targC, rl), rh);
      int nx = nv ? e : a2, ny = nv ? a2 : e;
      long long rem2 = llabs(nx - r0.ex) + llabs(ny - r0.ey);
      long long len = llabs(e - A) + llabs(a2 - t);
      long long sc = len + rem2 * 2 + DU(600);
      if (rem2 > DU(40000) && Ln < 2)
        sc += DU(4000);
      if (Ln == 0)
        sc += DU(6000);
      if (rem2 < DU(20000) && Ln >= 4)
        sc += DU(3000);
      out.push_back({sc, Ln, e});
    }
  }
  sort(out.begin(), out.end(), [](const PCand &a, const PCand &b) { return a.sc < b.sc; });
  if ((int)out.size() > beamW)
    out.resize(beamW);
}

bool Router::probe(Net &N, int netId, const Req &r0) {

  spent = 0;
  spendCap = probeBudget;
  Req wr = r0;
  setWindow(wr, inRepair ? repWin : 20000);
  vector<PFrame> st;
  st.push_back(PFrame{r0.L0, r0.t0, r0.a0});
  probeCands(netId, r0, wr, st, r0.L0, r0.t0, r0.a0, 0, st.back().cands);
  int expansions = 0;
  int pShoves = 0;
  long long bestRem = LLONG_MAX;
  auto undoTop = [&]() {
    PFrame &f = st.back();
    if (f.hasRun)
      OCC[f.run.L].del(f.run.t, f.run.a - LI[f.run.L].pad, f.run.b + LI[f.run.L].pad, netId);
    if (f.hasVia)
      CUT[f.via.k].del(f.via.x, f.via.y, netId);
    st.pop_back();
  };
  int expCap = inRepair ? repExp : probeExp;
  while (!st.empty() && expansions < expCap && !overWork()) {
    PFrame &F = st.back();
    if (F.next >= (int)F.cands.size() || st.size() > (inRepair ? 80u : 40u)) {
      undoTop();
      continue;
    }
    PCand c = F.cands[F.next++];
    int L = F.L, t = F.t, A = F.A;
    PFrame nf{c.Ln, c.e, t};
    nf.hasRun = true;
    nf.run = Seg{L, t, min(A, c.e), max(A, c.e)};
    int x, y;
    Searcher::viaPt(L, t, c.e, x, y);
    int kk = max(L, c.Ln);
    // candidates can be stale after shoves made deeper in the search: re-validate
    if (!OCC[L].isFree(t, nf.run.a - LI[L].pad, nf.run.b + LI[L].pad, netId) ||
        CUT[kk].check(x, y, netId) < 0)
      continue;
    OCC[L].add(nf.run.t, nf.run.a - LI[L].pad, nf.run.b + LI[L].pad, netId);
    if (CUT[kk].check(x, y, netId) == 0) {
      CUT[kk].add(x, y, netId);
      nf.hasVia = true;
      nf.via = {kk, x, y};
    }
    st.push_back(nf);
    expansions++;
    PFrame &G = st.back();
    int cx = LI[G.L].vert ? G.t : G.A, cy = LI[G.L].vert ? G.A : G.t;
    long long rem = llabs(cx - r0.ex) + llabs(cy - r0.ey);
    // finish?
    Req r = r0;
    r.L0 = G.L;
    r.t0 = G.t;
    r.a0 = G.A;
    r.sx = cx;
    r.sy = cy;
    r.W = DU(2000);
    setWindow(r, 4000);
    if ((rem < finishRem || expansions % 4 == 1) && tryPlans(N, netId, r, 6, 300, 4)) {
      for (auto &f : st) {
        if (f.hasRun)
          N.segs.push_back(f.run);
        if (f.hasVia)
          N.vias.push_back(f.via);
      }

      return true;
    }
    // prune runs that wander away
    if (bestRem != LLONG_MAX && rem > bestRem + DU(60000)) {
      G.cands.clear();
      continue;
    }
    bestRem = min(bestRem, rem);
    if (inRepair && pShoves < probeShoveMax && G.L >= 1) {
      // push-and-shove along the run direction: clear the next stretch of this track towards the target
      bool v = LI[G.L].vert;
      int targ = v ? r0.ey : r0.ex;
      int wlo = v ? wr.wy0 : wr.wx0, whi = v ? wr.wy1 : wr.wx1;
      int rlo, rhi, P = LI[G.L].pad;
      if (OCC[G.L].reach(G.t, G.A, P, netId, min(wlo, G.A), max(whi, G.A), rlo, rhi)) {
        int lo = 0, hi = -1;
        if (targ > rhi + DU(1000) && rhi < whi) {
          lo = rhi + P;
          hi = min(targ, rhi + probeShoveLen) + P;
        } else if (targ < rlo - DU(1000) && rlo > wlo) {
          hi = rlo - P;
          lo = max(targ, rlo - probeShoveLen) - P;
        }
        if (hi > lo) {
          vector<Iv> cs;
          OCC[G.L].conflicts(G.t, lo, hi, netId, cs);
          bool movable = !cs.empty() && cs.size() <= 3;
          for (auto &iv : cs)
            if (iv.net < 0)
              movable = false;
          if (movable) {
            pShoves++;
            clearRegion(netId, G.L, G.t, lo, hi);
          }
        }
      }
    }
    probeCands(netId, r0, wr, st, G.L, G.t, G.A, (int)st.size(), G.cands);
  }
  while (!st.empty())
    undoTop();
  lastBestRem = bestRem;

  return false;
}
