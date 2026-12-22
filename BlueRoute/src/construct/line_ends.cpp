// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/constructor.hpp"

// R3 at commit (RULES.md): every merged same-net polygon on a track must be at least Lmin long.
// Polygons are built exactly as defRoute writes them (segments and via pads, gaps < S filled);
// short ones (typically bare stacked-via pads) are extended into free space, R2-clean if possible.
void fixMinArea() {
  long long nShort = 0, nFix = 0, nFixNoR2 = 0;
  bool save = r2on;
  for (size_t i = 0; i < NETS.size(); i++) {
    Net &N = NETS[i];
    map<pair<int, int>, vector<pair<int, int>>> byT;
    for (const Seg &sg : N.segs)
      byT[{sg.L, sg.t}].push_back({sg.a - LI[sg.L].pad, sg.b + LI[sg.L].pad});
    for (const Via &v : N.vias)
      for (int L : {v.k - 1, v.k}) {
        if (L < 0 || L > MAXL)
          continue;
        int t = LI[L].vert ? v.x : v.y, a = LI[L].vert ? v.y : v.x;
        byT[{L, t}].push_back({a - LI[L].pad, a + LI[L].pad});
      }
    for (auto &kv : byT) {
      int L = kv.first.first, t = kv.first.second;
      if (!onTrack(L, t))
        continue;
      auto &v = kv.second;
      sort(v.begin(), v.end());
      int S = LI[L].S, P = LI[L].pad, Lm = asap7::minLengthNm[L] * KS;
      size_t k = 0;
      while (k < v.size()) {
        int lo = v[k].first, hi = v[k].second;
        size_t j = k + 1;
        while (j < v.size() && v[j].first < hi + S) {
          hi = max(hi, v[j].second);
          j++;
        }
        k = j;
        if (hi - lo >= Lm)
          continue;
        nShort++;
        int need = Lm - (hi - lo);
        int opts[3][2] = {{lo, lo + Lm}, {hi - Lm, hi}, {lo - need / 2, hi + need - need / 2}};
        bool done = false;
        for (int pass = 0; pass < 2 && !done; pass++) {
          r2on = pass == 0;
          for (auto &o : opts)
            if (OCC[L].isFree(t, o[0], o[1], (int)i)) {
              OCC[L].add(t, o[0], o[1], (int)i);
              N.segs.push_back({L, t, o[0] + P, o[1] - P});
              done = true;
              if (pass)
                nFixNoR2++;
              else
                nFix++;
              break;
            }
        }
      }
    }
  }
  r2on = save;
  fprintf(stderr, "[minarea] short polygons %lld, extended %lld (+%lld without R2), left %lld\n", nShort,
          nFix, nFixNoR2, nShort - nFix - nFixNoR2);
}

// R2 at commit: facing line ends on one-pitch neighbour tracks with 0 <= d < C are fixed by
// extending one of the two polygons just past the other's end (overlap, PRL > 0, is legal).
// Polygons are built like defRoute (segments + via pads, gaps < S filled); fixed shapes come from OCC.
struct Poly {
  int lo, hi, net;
};
static void buildPolys(int L, vector<vector<Poly>> &P) {
  P.assign(TRK[L].size(), {});
  for (size_t i = 0; i < NETS.size(); i++) {
    const Net &N = NETS[i];
    map<int, vector<pair<int, int>>> byT;
    for (const Seg &sg : N.segs)
      if (sg.L == L)
        byT[sg.t].push_back({sg.a - LI[L].pad, sg.b + LI[L].pad});
    for (const Via &v : N.vias)
      if (v.k - 1 == L || v.k == L) {
        int t = LI[L].vert ? v.x : v.y, a = LI[L].vert ? v.y : v.x;
        byT[t].push_back({a - LI[L].pad, a + LI[L].pad});
      }
    for (auto &kv : byT) {
      if (!onTrack(L, kv.first))
        continue;
      auto &v = kv.second;
      sort(v.begin(), v.end());
      int ti = trackIdx(L, kv.first);
      size_t k = 0;
      while (k < v.size()) {
        int lo = v[k].first, hi = v[k].second;
        size_t j = k + 1;
        while (j < v.size() && v[j].first < hi + LI[L].S) {
          hi = max(hi, v[j].second);
          j++;
        }
        k = j;
        P[ti].push_back({lo, hi, (int)i});
      }
    }
  }
  // fixed shapes (cell OBS, pins of no net) stay as they are
  for (size_t ti = 0; ti < P.size(); ti++) {
    for (int b = 0; b < OCC[L].nb; b++)
      for (const Iv &iv : OCC[L].bin((int)ti, b))
        if (iv.net < 0 && (b == 0 || OCC[L].bi(iv.lo) == b))
          P[ti].push_back({iv.lo, iv.hi, iv.net});
    sort(P[ti].begin(), P[ti].end(), [](const Poly &a, const Poly &b) { return a.lo < b.lo; });
  }
}
void fixR2() {
  long long nViol = 0, nFix = 0;
  bool save = r2on;
  r2on = true;
  for (int L = 0; L <= MAXL; L++) {
    int C = L < 2 ? R2C : 2 * R2C, Pd = LI[L].pad;
    for (int round = 0; round < 2; round++) {
      vector<vector<Poly>> P;
      buildPolys(L, P);
      for (int ti = 0; ti + 1 < (int)P.size(); ti++) {
        if (abs(TRK[L][ti + 1] - TRK[L][ti]) > R2ADJ * LI[L].tp / 100)
          continue;
        for (int side = 0; side < 2; side++) {
          const vector<Poly> &A = P[ti + side], &B = P[ti + 1 - side];
          int tA = TRK[L][ti + side], tB = TRK[L][ti + 1 - side];
          size_t j = 0;
          for (const Poly &a : A) {
            while (j < B.size() && B[j].lo < a.hi)
              j++;
            for (size_t q = j; q < B.size() && B[q].lo - a.hi < C; q++) {
              const Poly &b = B[q];
              if (a.net == b.net && a.net < 0)
                continue;
              if (round == 0)
                nViol++;
              bool done = false;
              // extend a's end past b's start, or b's start back before a's end
              if (a.net >= 0 && OCC[L].isFree(tA, a.lo, b.lo + 8, a.net)) {
                OCC[L].add(tA, a.hi - 2 * Pd, b.lo + 8, a.net);
                NETS[a.net].segs.push_back({L, tA, a.hi - Pd, b.lo + 8 - Pd});
                done = true;
              } else if (b.net >= 0 && OCC[L].isFree(tB, a.hi - 8, b.hi, b.net)) {
                OCC[L].add(tB, a.hi - 8, b.lo + 2 * Pd, b.net);
                NETS[b.net].segs.push_back({L, tB, a.hi - 8 + Pd, b.lo + Pd});
                done = true;
              }
              if (done)
                nFix++;
              break;
            }
          }
        }
      }
    }
  }
  r2on = save;
  fprintf(stderr, "[r2fix] facing line ends %lld, fixed %lld\n", nViol, nFix);
}
