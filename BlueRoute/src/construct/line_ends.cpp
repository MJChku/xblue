// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/polygon_fit.hpp"
#include "brx/constructor.hpp"

// R3 at commit (RULES.md): every merged same-net polygon on a track must be at least Lmin long.
// Polygons are built exactly as defRoute writes them (segments and via pads, gaps < S filled);
// short ones (typically bare stacked-via pads) are extended into free space, R2-clean if possible.
void fixMinArea() {
  long long nShort = 0, nFix = 0, nFixNoR2 = 0;
  bool save = r2on;
  struct Short {
    int layer, track, lo, hi, net, required;
  };
  constexpr int chunk = 512;
  vector<vector<Short>> shorts((NETS.size() + chunk - 1) / chunk);
#pragma omp parallel for schedule(dynamic, 1) if (shorts.size() > 1)
  for (size_t part = 0; part < shorts.size(); ++part) {
    vector<Seg> spans;
    for (size_t i = part * chunk; i < min(NETS.size(), (part + 1) * chunk); ++i) {
      const auto &n = NETS[i];
      spans.assign(n.segs.begin(), n.segs.end());
      for (auto v : n.vias)
        for (int l : {v.k - 1, v.k})
          if (l >= 0 && l <= MAXL) {
            int t = LI[l].vert ? v.x : v.y, a = LI[l].vert ? v.y : v.x;
            spans.push_back({l, t, a, a});
          }
      sort(spans.begin(), spans.end(),
           [](Seg a, Seg b) { return tie(a.L, a.t, a.a, a.b) < tie(b.L, b.t, b.a, b.b); });
      for (size_t j = 0; j < spans.size();) {
        Seg s = spans[j++];
        int pad = LI[s.L].pad, hi = s.b + pad, lo = s.a - pad;
        while (j < spans.size() && spans[j].L == s.L && spans[j].t == s.t &&
               spans[j].a - pad < hi + LI[s.L].S)
          hi = max(hi, spans[j++].b + pad);
        if (!onTrack(s.L, s.t))
          continue;
        int required = brx::requiredLength(s.L, s.t, lo, hi, n.vias);
        if (hi - lo >= required)
          continue;
        if (!n.wjogs.empty()) {
          // A polygon that jogs join to runs on other tracks counts all of them.
          long long jogged = -1;
          for (const Seg &sg : n.segs)
            if (jogged < 0 && sg.L == s.L && sg.t == s.t && sg.a - pad >= lo && sg.b + pad <= hi)
              jogged = joggedLength(n.segs, n.wjogs, sg);
          if (jogged >= 0 && jogged >= brx::requiredLength(s.L, s.t, 0, 0, {}))
            continue;
        }
        shorts[part].push_back({s.L, s.t, lo, hi, int(i), required});
      }
    }
  }
  // Only short polygons need the live board. Replay them in net, track
  // and along-track order so each extension sees the same earlier edits.
  for (const auto &part : shorts)
    for (auto [L, t, lo, hi, i, required] : part) {
      int Lm = required, P = LI[L].pad;
      nShort++;
      int need = Lm - (hi - lo);
      int opts[3][2] = {{lo, lo + Lm}, {hi - Lm, hi}, {lo - need / 2, hi + need - need / 2}};
      bool done = false;
      for (int pass = 0; pass < 2 && !done; pass++) {
        r2on = pass == 0;
        for (auto &o : opts)
          if (OCC[L].isFree(t, o[0], o[1], (int)i)) {
            OCC[L].add(t, o[0], o[1], (int)i);
            NETS[i].segs.push_back({L, t, o[0] + P, o[1] - P});
            done = true;
            if (pass)
              nFixNoR2++;
            else
              nFix++;
            break;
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
  const auto &occ = OCC[L];
  size_t first = size_t(ti) * occ.nb;
  occ.bins.visit(first, first + occ.nb, [&](size_t i, const auto &bin) {
    for (auto iv : bin)
      if (iv.physical && iv.net < 0 && (i == first || size_t(occ.bi(iv.lo)) == i - first))
        polys.push_back({iv.lo, iv.hi, iv.net});
  });
  sort(polys.begin(), polys.end(), [](Poly a, Poly b) { return a.lo < b.lo; });
}
void fixR2() {
  long long nViol = 0, nFix = 0;
  bool save = r2on;
  r2on = true;
  // Bucket the layout once. Spacing and occupancy depend only on the
  // current layer, so each layer can process its two rounds independently.
  array<TrackPolys, NLMAX> layers;
  array<vector<pair<int, Seg>>, NLMAX> edits;
  for (int l = 0; l <= MAXL; ++l)
    layers[l].resize(TRK[l].size());
  // Scatter contiguously by net first, then concatenate each track stripe
  // in shard order. No concurrent push targets the same track vector.
  constexpr int stripes = 32;
  struct Span {
    int track;
    Poly poly;
  };
  using Shard = array<vector<Span>, NLMAX * stripes>;
  int shards = min<int>(omp_get_max_threads(), max<size_t>(1, NETS.size() / 2048));
  vector<Shard> spans(shards);
#pragma omp parallel for schedule(static) if (shards > 1)
  for (int sh = 0; sh < shards; ++sh)
    for (size_t id = NETS.size() * sh / shards; id < NETS.size() * (sh + 1) / shards; ++id) {
      auto add = [&](int l, int t, int lo, int hi) {
        if (l > MAXL || !onTrack(l, t))
          return;
        int ti = trackIdx(l, t), stripe = size_t(ti) * stripes / TRK[l].size();
        spans[sh][l * stripes + stripe].push_back({ti, {lo - LI[l].pad, hi + LI[l].pad, int(id)}});
      };
      for (auto seg : NETS[id].segs)
        add(seg.L, seg.t, seg.a, seg.b);
      for (auto v : NETS[id].vias)
        for (int l : {v.k - 1, v.k})
          if (l >= 0) {
            int a = LI[l].vert ? v.y : v.x;
            add(l, LI[l].vert ? v.x : v.y, a, a);
          }
    }
#pragma omp parallel for schedule(dynamic, 1) if (shards > 1)
  for (int task = 0; task < (MAXL + 1) * stripes; ++task) {
    int l = task / stripes, stripe = task % stripes;
    auto &tracks = layers[l];
    for (auto &shard : spans) {
      for (auto &s : shard[task])
        tracks[s.track].push_back(s.poly);
      vector<Span>().swap(shard[task]);
    }
    for (size_t ti = (tracks.size() * stripe + stripes - 1) / stripes;
         ti < (tracks.size() * (stripe + 1) + stripes - 1) / stripes; ++ti)
      mergeTrack(l, ti, tracks[ti]);
  }
#pragma omp parallel for schedule(dynamic, 1) reduction(+:nViol,nFix) if(NETS.size() >= 256)
  for (int L = 0; L <= MAXL; L++) {
    auto &P = layers[L];
    vector<char> dirty(P.size(), false);
    int C = r2C(L), Pd = LI[L].pad;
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
              int overlap = max(KS, rule::minimumOverlap(L));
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
