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
// extending one polygon to the minimum positive overlap allowed on that layer.
// Polygons are built like defRoute (segments + via pads, gaps < S filled); fixed shapes come from OCC.
struct Poly {
  int lo, hi, net;
};
using TrackPolys = vector<vector<Poly>>;
static void mergeTrack(int L, int ti, vector<Poly> &polys) {
  // Start with signal spans only. Sorting by net first recreates the
  // original per-net merge order before the final along-track sort.
  polys.erase(remove_if(polys.begin(), polys.end(), [](Poly p) { return p.net < 0; }), polys.end());
  sort(polys.begin(), polys.end(), [](Poly a, Poly b) {
    return tie(a.net, a.lo, a.hi) < tie(b.net, b.lo, b.hi);
  });
  size_t count = 0;
  for (auto p : polys) {
    if (count && polys[count - 1].net == p.net && p.lo < polys[count - 1].hi + LI[L].S)
      polys[count - 1].hi = max(polys[count - 1].hi, p.hi);
    else
      polys[count++] = p;
  }
  polys.resize(count);
  for (int b = 0; b < OCC[L].nb; ++b)
    for (auto iv : OCC[L].bin(ti, b))
      if (iv.physical && iv.net < 0 && (b == 0 || OCC[L].bi(iv.lo) == b))
        polys.push_back({iv.lo, iv.hi, iv.net});
  sort(polys.begin(), polys.end(), [](Poly a, Poly b) { return a.lo < b.lo; });
}
void fixR2() {
  long long nViol = 0, nFix = 0;
  bool save = r2on;
  r2on = true;
  // Bucket the layout once. Spacing and occupancy depend only on the
  // current layer, so each layer can process its two rounds independently.
  array<TrackPolys, NL> layers;
  array<vector<pair<int, Seg>>, NL> edits;
  for (int l = 0; l <= MAXL; ++l)
    layers[l].resize(TRK[l].size());
  for (int id = 0; id < int(NETS.size()); ++id) {
    auto add = [&](int l, int t, int lo, int hi) {
      if (l <= MAXL && onTrack(l, t))
        layers[l][trackIdx(l, t)].push_back({lo - LI[l].pad, hi + LI[l].pad, id});
    };
    for (auto s : NETS[id].segs)
      add(s.L, s.t, s.a, s.b);
    for (auto v : NETS[id].vias)
      for (int l : {v.k - 1, v.k})
        if (l >= 0) {
          int a = LI[l].vert ? v.y : v.x;
          add(l, LI[l].vert ? v.x : v.y, a, a);
        }
  }
#pragma omp parallel for schedule(dynamic, 1) reduction(+:nViol,nFix) if(NETS.size() >= 256)
  for (int L = 0; L <= MAXL; L++) {
    auto &P = layers[L];
    vector<char> dirty(P.size(), true);
    int C = L < 2 ? R2C : 2 * R2C, Pd = LI[L].pad;
    for (int round = 0; round < 2; round++) {
      for (int ti = 0; ti < int(P.size()); ++ti)
        if (dirty[ti])
          mergeTrack(L, ti, P[ti]);
      auto firstEdit = edits[L].size();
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
              // M4/M5 adjacent tracks need 44 nm of parallel overlap.
              int overlap = max(KS, asap7::minimumOverlap(L));
              if (a.net >= 0 && OCC[L].isFree(tA, a.lo, b.lo + overlap, a.net)) {
                OCC[L].add(tA, a.hi - 2 * Pd, b.lo + overlap, a.net);
                edits[L].emplace_back(a.net, Seg{L, tA, a.hi - Pd, b.lo + overlap - Pd});
                done = true;
              } else if (b.net >= 0 && OCC[L].isFree(tB, a.hi - overlap, b.hi, b.net)) {
                OCC[L].add(tB, a.hi - overlap, b.lo + 2 * Pd, b.net);
                edits[L].emplace_back(b.net, Seg{L, tB, a.hi - overlap + Pd, b.lo + Pd});
                done = true;
              }
              if (done)
                nFix++;
              break;
            }
          }
        }
      }
      if (!round) {
        fill(dirty.begin(), dirty.end(), false);
        for (size_t i = firstEdit; i < edits[L].size(); ++i) {
          auto [id, seg] = edits[L][i];
          int ti = trackIdx(L, seg.t);
          P[ti].push_back({seg.a - Pd, seg.b + Pd, id});
          dirty[ti] = true;
        }
      }
    }
  }
  for (const auto &layer : edits)
    for (auto [id, seg] : layer)
      NETS[id].segs.push_back(seg);
  r2on = save;
  fprintf(stderr, "[r2fix] facing line ends %lld, fixed %lld\n", nViol, nFix);
}
