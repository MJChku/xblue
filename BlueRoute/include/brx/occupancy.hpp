// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/layout.hpp"
#include "brx/bucket_grid.hpp"
struct Iv {
  int lo, hi, net;
  bool physical = true; // false for clearance envelopes projected from fixed polygons
  bool halo = false;    // a halo claim beside a clock or NDR net's metal, not metal
  bool hard = false;    // a halo that holds an NDR net's rule spacing: never lifted or ignored
};
// Non-default rules (DEF NONDEFAULTRULES SPACING): hard spacing of an NDR
// net's metal to every other net's metal on each routing layer. ndrClass[net]
// indexes ndrSpacing (-1: default rule); ndrSpacing[c][L] is the rule's
// spacing in construction units, 0 where it asks no more than the default.
inline bool anyNdr = false;
inline vector<int> ndrClass;
inline vector<array<int, NLMAX>> ndrSpacing;
// The tracks one wire of class c takes on its worst layer: its own and the
// neighbours its spacing reaches on both sides.
inline vector<int> ndrTracks;
// Pin-access taper (DEF TAPER semantics, as OpenROAD drt writes at every
// pin access): an NDR net's wire inside a box around the access of one of
// its terminals keeps the default rule. The box lies on the terminal's
// access layer (routing layer 0 for a cell pin, the pin's layer for an IO
// or macro pin): tracks t0..t1, along a0..a1.
struct TaperBox {
  int L, t0, t1, a0, a1;
};
inline vector<vector<TaperBox>> ndrTapers;
inline const TaperBox *ndrTaper(int net, int L, int t, int lo, int hi) {
  if (net < 0 || net >= int(ndrTapers.size()))
    return nullptr;
  for (const auto &b : ndrTapers[net])
    if (b.L == L && b.t0 <= t && t <= b.t1 && lo < b.a1 && hi > b.a0)
      return &b;
  return nullptr;
}
inline bool hardNdr(int net) { return anyNdr && net >= 0 && net < int(ndrClass.size()) && ndrClass[net] >= 0; }
inline int ndrSpace(int net, int L) {
  if (!anyNdr || net < 0 || net >= int(ndrClass.size()) || ndrClass[net] < 0)
    return 0;
  return ndrSpacing[ndrClass[net]][L];
}
// Along-track clearance (construction units) between metal on a track that
// lies `across` away (centre to centre) and an NDR shape of spacing sn:
// with both wires of the layer's default width the corners keep sn
// (Euclidean) when the ends are this far apart along the tracks; -1 when
// the track is far enough at any along distance.
inline int ndrAlong(int L, int across, int sn) {
  long long g = abs(across) - 2LL * LI[L].ext;
  if (g >= sn)
    return -1;
  if (g <= 0)
    return sn;
  return int(ceil(sqrt(double(1LL * sn * sn - g * g))));
}
const int BSH = 12; // 4096 DBU bins along a track; each bin sorted by lo
inline constexpr int R2ADJ = 130;
inline bool r2on = false;
// The R2 stagger of layer L. A layer without a corner rule keeps a margin of
// 20 DBU (40 above layer 1) in construction; the last-resort pin access
// (r2margin off) holds only the LEF rule.
inline bool r2margin = true;
inline int r2C(int L) { return rule::corner[L] ? rule::corner[L] * KS : r2margin ? (L < 2 ? 160 : 320) : 0; }
struct Occ {
  int L = 0, S = 0, nb = 0, tn = 0;
  BucketGrid<Iv> bins;
  // Imported wide/irregular shapes may project over fixed pins of other owners.
  bool overlappingFixed = false;
  void init(int L_, int alongMax) {
    overlappingFixed = false;
    L = L_;
    S = LI[L].S;
    tn = LI[L].tn;
    nb = (alongMax >> BSH) + 2;
    bins.reset((size_t)tn * nb);
    // which neighbour tracks lie one pitch away (R2ADJ): bit 0 the lower, bit 1 the upper
    r2adj.assign(tn, 0);
    for (int ti = 0; ti < tn && ti < (int)TRK[L].size(); ti++)
      for (int dt : {-1, 1})
        if (ti + dt >= 0 && ti + dt < min(tn, (int)TRK[L].size()) && abs(TRK[L][ti + dt] - TRK[L][ti]) <= R2ADJ * LI[L].tp / 100)
          r2adj[ti] |= dt < 0 ? 1 : 2;
  }
  vector<uint8_t> r2adj;
  inline int bi(int a) const {
    a >>= BSH;
    return a < 0 ? 0 : (a >= nb ? nb - 1 : a);
  }
  inline const vector<Iv> &bin(int ti, int b) const { return bins[(size_t)ti * nb + b]; }
  // first index with lo >= v
  static inline size_t lb(const vector<Iv> &v, int x) {
    size_t a = 0, b = v.size();
    while (a < b) {
      size_t m = (a + b) >> 1;
      if (v[m].lo < x)
        a = m + 1;
      else
        b = m;
    }
    return a;
  }
  [[gnu::always_inline]] bool isFree(int t, int lo, int hi, int net) const {
    if (int sn = ndrSpace(net, L))
      return isFreeNdr(t, lo, hi, net, sn);
    return isFreeGap(t, lo, hi, net, S);
  }
  [[gnu::always_inline]] bool isFreeGap(int t, int lo, int hi, int net, int S) const {
    int ti = trackIdx(L, t);
    int qlo = lo - S, qhi = hi + S;
    int b0 = bi(qlo), b1 = bi(qhi);
    for (int b = b0; b <= b1; b++) {
      const vector<Iv> &v = bin(ti, b);
      if (v.empty())
        continue;
      size_t p = lb(v, qhi); // all before p have lo < qhi
      int n1 = INT_MIN;
      for (size_t i = p; i-- > 0;) {
        const Iv &iv = v[i];
        if (iv.net == net)
          continue;
        if (iv.hi > qlo)
          return false;
        // The NDR halos of different nets may overlap each other.
        if (anyNdr && iv.halo)
          continue;
        // intervals of other nets are disjoint: only n1's own (nested) intervals can still reach further
        if (n1 == INT_MIN)
          n1 = iv.net;
        else if (iv.net != n1 && !overlappingFixed)
          break;
      }
    }
    return !r2on || r2ok(ti, t, lo, hi, net);
  }
  // Whether metal of another net that is not a halo claim overlaps
  // [lo, hi] on track index ti (the net's fixed shapes on the refinement
  // board, owner -3 - net, are its own).
  bool foreignMetal(int ti, int lo, int hi, int net) const {
    for (int b = bi(lo), b1 = bi(hi); b <= b1; b++) {
      const vector<Iv> &v = bin(ti, b);
      for (size_t i = 0, p = lb(v, hi); i < p; i++)
        if (v[i].net != net && v[i].net != -3 - net && !v[i].halo && v[i].hi > lo)
          return true;
    }
    return false;
  }
  // The tracks beside track index ti whose metal an NDR shape of spacing
  // sn must keep clear: f(track index, along clearance) for each.
  template <class F> bool ndrNeighbours(int ti, int sn, F f) const {
    const auto &tracks = TRK[L];
    int n = min(tn, int(tracks.size()));
    for (int d : {-1, 1})
      for (int tj = ti + d; tj >= 0 && tj < n; tj += d) {
        int m = ndrAlong(L, tracks[tj] - tracks[ti], sn);
        if (m < 0)
          break;
        if (!f(tj, m))
          return false;
      }
    return true;
  }
  // isFree for an NDR net: its own track keeps the rule spacing along the
  // track, and the tracks beside it hold no other net's metal within the
  // rule's reach (other nets' halo claims are not metal).
  bool isFreeNdr(int t, int lo, int hi, int net, int sn) const {
    if (const auto *b = ndrTaper(net, L, t, lo, hi)) {
      // inside the taper the default rule; the rule again beyond it
      int b2 = b->a0, b3 = b->a1;
      return isFreeGap(t, lo, hi, net, S) && (lo >= b2 || isFreeNdrPlain(t, lo, min(hi, b2), net, sn)) &&
             (hi <= b3 || isFreeNdrPlain(t, max(lo, b3), hi, net, sn));
    }
    return isFreeNdrPlain(t, lo, hi, net, sn);
  }
  bool isFreeNdrPlain(int t, int lo, int hi, int net, int sn) const {
    int ti = trackIdx(L, t);
    if (!isFreeGap(t, lo, hi, net, max(S, sn)))
      return false;
    return ndrNeighbours(ti, sn, [&](int tj, int m) { return !foreignMetal(tj, lo - m, hi + m, net); });
  }
  // Return gaps in metal and this owner’s existing halos. Halos of
  // different owners may overlap and must survive independent release.
  void uncovered(int t, int lo, int hi, int owner, vector<array<int, 2>> &out) const {
    out.clear();
    int ti = trackIdx(L, t);
    vector<array<int, 2>> cover;
    for (int b = bi(lo), b1 = bi(hi); b <= b1; b++) {
      const vector<Iv> &v = bin(ti, b);
      for (size_t i = 0, p = lb(v, hi + 1); i < p; i++)
        if (v[i].hi >= lo && (!v[i].halo || v[i].net == owner))
          cover.push_back({v[i].lo, v[i].hi});
    }
    sort(cover.begin(), cover.end());
    int a = lo;
    for (auto [c, d] : cover) {
      if (c > a)
        out.push_back({a, min(hi, c - 1)});
      a = max(a, d + 1);
      if (a > hi)
        return;
    }
    if (a <= hi)
      out.push_back({a, hi});
  }
  // R2 (RULES.md): on a one-pitch neighbour track, no other-net end may face ours with 0 <= d < C.
  // C is the LEF58_CORNERSPACING convex-corner spacing (r2C).
  [[gnu::always_inline]] bool r2ok(int ti, int t, int lo, int hi, int net) const {
    int C = r2C(L);
    if (!C)
      return true;
    int adj = r2adj[ti];
    if (!adj)
      return true;
    int b0 = bi(lo - C), b1 = bi(hi + C);
    for (int dt = -1; dt <= 1; dt += 2) {
      int tj = ti + dt;
      if (!(adj & (dt < 0 ? 1 : 2)))
        continue; // not a true one-pitch neighbour
      for (int b = b0; b <= b1; b++)
        for (const Iv &iv : bins[(size_t)tj * nb + b]) {
          if (iv.lo > hi + C)
            break;
          if (iv.net == net || !iv.physical)
            continue;
          if (iv.hi <= lo && lo - iv.hi < C)
            return false;
          if (iv.lo >= hi && iv.lo - hi < C)
            return false;
        }
    }
    return true;
  }
  void conflicts(int t, int lo, int hi, int net, vector<Iv> &out) const {
    int ti = trackIdx(L, t);
    int b0 = bi(lo - S), b1 = bi(hi + S);
    for (int b = b0; b <= b1; b++)
      for (const Iv &iv : bin(ti, b))
        if (iv.net != net && iv.lo < hi + S && iv.hi > lo - S) {
          bool dup = false;
          for (auto &o : out)
            if (o.lo == iv.lo && o.hi == iv.hi && o.net == iv.net)
              dup = true;
          if (!dup)
            out.push_back(iv);
        }
  }
  void add(int t, int lo, int hi, int net, bool physical = true, bool halo = false, bool hard = false) {
    if (!onTrack(L, t)) {
      fprintf(stderr, "BAD TRACK add L%d t%d [%d,%d] net %d\n", L, t, lo, hi, net);
      abort();
    }
    int ti = trackIdx(L, t);
    for (int b = bi(lo); b <= bi(hi); b++) {
      auto &v = bins.write((size_t)ti * nb + b);
      v.insert(v.begin() + lb(v, lo), Iv{lo, hi, net, physical, halo, hard});
    }
  }
  void del(int t, int lo, int hi, int net) {
    int ti = trackIdx(L, t);
    for (int b = bi(lo); b <= bi(hi); b++) {
      auto &v = bins.write((size_t)ti * nb + b);
      for (size_t i = lb(v, lo); i < v.size() && v[i].lo == lo; i++)
        if (v[i].hi == hi && v[i].net == net) {
          v.erase(v.begin() + i);
          break;
        }
    }
  }
  // centre-line reach from A (both ends padded by P) within [wlo, whi]; false if A itself is blocked
  [[gnu::always_inline]] bool reach(int t, int A, int P, int net, int wlo, int whi, int &rlo, int &rhi) const {
    if (int sn = ndrSpace(net, L))
      return reachNdr(t, A, P, net, wlo, whi, rlo, rhi, sn);
    return reachGap(t, A, P, net, wlo, whi, rlo, rhi, S);
  }
  // reach for an NDR net: the own track with the rule spacing along it, cut
  // short where other nets' metal beside it comes within the rule's reach.
  bool reachNdr(int t, int A, int P, int net, int wlo, int whi, int &rlo, int &rhi, int sn) const {
    if (const auto *b = ndrTaper(net, L, t, A, A + 1)) {
      // the default reach inside the taper, the rule's beyond its ends
      int b2 = b->a0, b3 = b->a1;
      if (!reachGap(t, A, P, net, wlo, whi, rlo, rhi, S))
        return false;
      int l2, h2;
      if (rhi > b3)
        rhi = reachNdrPlain(t, b3, P, net, b3, rhi, l2, h2, sn) ? min(rhi, h2) : b3;
      if (rlo < b2)
        rlo = reachNdrPlain(t, b2, P, net, rlo, b2, l2, h2, sn) ? max(rlo, l2) : b2;
      return true;
    }
    return reachNdrPlain(t, A, P, net, wlo, whi, rlo, rhi, sn);
  }
  bool reachNdrPlain(int t, int A, int P, int net, int wlo, int whi, int &rlo, int &rhi, int sn) const {
    if (!isFreeNdrPlain(t, A - P, A + P, net, sn) || !reachGap(t, A, P, net, wlo, whi, rlo, rhi, max(S, sn)))
      return false;
    int ti = trackIdx(L, t);
    ndrNeighbours(ti, sn, [&](int tj, int m) {
      int s1 = A + P + m, s0 = A - P - m;
      for (int b = bi(s1); b < nb && (b << BSH) <= rhi + P + m; b++) {
        const vector<Iv> &v = bin(tj, b);
        size_t i = lb(v, s1);
        while (i < v.size() && (v[i].net == net || v[i].halo))
          i++;
        if (i < v.size()) {
          rhi = min(rhi, v[i].lo - m - P);
          break;
        }
      }
      for (int b = bi(s0); b >= 0 && ((b + 1) << BSH) >= rlo - P - m; b--) {
        const vector<Iv> &v = bin(tj, b);
        bool found = false;
        for (size_t i = 0, p = lb(v, s0); i < p; i++)
          if (v[i].net != net && !v[i].halo) {
            rlo = max(rlo, v[i].hi + m + P);
            found = true;
          }
        if (found)
          break;
      }
      return true;
    });
    return rlo <= A && A <= rhi;
  }
  [[gnu::always_inline]] bool reachGap(int t, int A, int P, int net, int wlo, int whi, int &rlo, int &rhi,
                                       int S) const {
    int ti = trackIdx(L, t);
    rlo = wlo;
    rhi = whi;
    int s0 = A - P - S, s1 = A + P + S; // start conflict zone
    // start blocked?
    if (!isFree(t, A - P, A + P, net))
      return false;
    // upward: first other-net interval with lo >= s1
    for (int b = bi(s1); b < nb; b++) {
      if ((b << BSH) > rhi + P + S)
        break;
      const vector<Iv> &v = bin(ti, b);
      bool found = false;
      for (size_t i = lb(v, s1); i < v.size(); i++)
        if (v[i].net != net) {
          rhi = min(rhi, v[i].lo - S - P);
          found = true;
          break;
        }
      if (found)
        break;
    }
    // downward: last other-net interval with hi <= s0 (i.e. lo < s0 since disjoint from the start zone)
    for (int b = bi(s0); b >= 0; b--) {
      if (((b + 1) << BSH) < rlo - P - S)
        break;
      const vector<Iv> &v = bin(ti, b);
      int n1 = INT_MIN;
      for (size_t i = lb(v, s0); i-- > 0;) {
        if (v[i].net == net)
          continue;
        if (anyNdr && v[i].halo) {
          rlo = max(rlo, v[i].hi + S + P);
          continue;
        }
        if (n1 == INT_MIN)
          n1 = v[i].net;
        else if (v[i].net != n1 && !overlappingFixed)
          break;
        rlo = max(rlo, v[i].hi + S + P);
      }
      if (n1 != INT_MIN)
        break;
    }
    return true;
  }
};

struct CutRec {
  int x, y, net;
  bool provisional = false;
};
// A via landing that reaches the next tracks (rule::lowerReach) blocks its
// own track and those over its length: claimed with the cut, and free of
// other nets' metal.
inline void wideLandings(int k, int x, int y, int net, bool add);
inline bool wideLandingsFree(int k, int x, int y, int net);
struct CutGrid {
  vector<vector<pair<int, int>>> exclusions; // indexed by routing track
  vector<vector<uint64_t>> excludedCrossings;
  bool exclusionsSorted = false;
  void mergeExclusions() {
    // Tracks are independent. Power-grid rows put millions of ranges here.
    // Most routing probes land on the perpendicular layer's track grid.
    // Index dense, immutable PG exclusions at exactly those coordinates.
    excludedCrossings.clear();
    bool crossings = k && !exclusions.empty();
    if (crossings)
      excludedCrossings.resize(exclusions.size());
#pragma omp parallel for schedule(dynamic, 256) if(exclusions.size() >= 4096)
    for (size_t i = 0; i < exclusions.size(); ++i) {
      auto &ranges = exclusions[i];
      sort(ranges.begin(), ranges.end());
      size_t count = 0;
      for (auto r : ranges) {
        if (count && r.first <= ranges[count - 1].second)
          ranges[count - 1].second = max(ranges[count - 1].second, r.second);
        else
          ranges[count++] = r;
      }
      ranges.resize(count);
      if (!crossings || ranges.size() < 8)
        continue;
      const auto &alongTracks = TRK[k - 1];
      auto &bits = excludedCrossings[i];
      bits.assign((alongTracks.size() + 63) / 64, 0);
      for (auto [lo, hi] : ranges) {
        size_t j = lowerTrackIndex(k - 1, lo);
        size_t end = upper_bound(alongTracks.begin() + j, alongTracks.end(), hi) - alongTracks.begin();
        // Set bits [j, end) a word at a time.
        for (; j < end && (j & 63); ++j)
          bits[j >> 6] |= uint64_t(1) << (j & 63);
        for (; j + 64 <= end; j += 64)
          bits[j >> 6] = ~uint64_t(0);
        for (; j < end; ++j)
          bits[j >> 6] |= uint64_t(1) << (j & 63);
      }
    }
    exclusionsSorted = true;
  }
  vector<array<int, 4>> exclusionBoxes; // retained for off-track macro vias
  bool excluded(int x, int y) const {
    if (exclusionBoxes.empty() && exclusions.empty())
      return false;
    int track = LI[k].vert ? x : y, along = LI[k].vert ? y : x;
    if (!onTrack(k, track)) {
      for (auto box : exclusionBoxes)
        if (box[0] <= track && track <= box[1] && box[2] <= along && along <= box[3])
          return true;
      return false;
    }
    if (exclusions.empty())
      return false;
    int ti = trackIdx(k, track);
    const auto &ranges = exclusions[ti];
    if (exclusionsSorted) {
      if (!excludedCrossings.empty() && !excludedCrossings[ti].empty() && onTrack(k - 1, along)) {
        int j = trackIdx(k - 1, along);
        return (excludedCrossings[ti][j >> 6] >> (j & 63)) & 1;
      }
      auto it = lower_bound(ranges.begin(), ranges.end(), along,
                            [](const auto &r, int a) { return r.second < a; });
      return it != ranges.end() && it->first <= along;
    }
    for (auto [lo, hi] : ranges)
      if (along >= lo && along <= hi)
        return true;
    return false;
  }
  int k = 0, c = 0, s = 0, nx = 0, ny = 0, sh = 10, D = 0;
  // Landings of the cut layers below and above on the shared routing layer
  // (side 0: layer k - 1 with cut k - 1; side 1: layer k with cut k + 1)
  // when either is wider than the wire: their spacing across tracks.
  const CutGrid *grids = nullptr;
  struct Shared {
    bool wide = false;
    int layer = 0, other = 0, pad = 0, span = 0, otherPad = 0, otherSpan = 0, reach = 0;
  } shared[2];
  bool sharedConflict(int x, int y, int) const {
    for (const auto &sh2 : shared) {
      if (!sh2.wide || grids[sh2.other].cells.size() == 0)
        continue;
      const CutGrid &g = grids[sh2.other];
      int i0 = max(0, (x - sh2.reach) >> g.sh), i1 = min(g.nx - 1, (x + sh2.reach) >> g.sh);
      int j0 = max(0, (y - sh2.reach) >> g.sh), j1 = min(g.ny - 1, (y + sh2.reach) >> g.sh);
      for (int i = i0; i <= i1; i++)
        for (int j = j0; j <= j1; j++)
          for (const CutRec &r : g.cells[(size_t)i * g.ny + j])
            if (rule::landingConflict(k, sh2.other, r.x - x, r.y - y)) // same net too: no metal joins them
              return true;
    }
    return false;
  }
  BucketGrid<CutRec> cells;
  // One byte per pair of crossing routing tracks. The high bit denotes an
  // exact cut, the low bits count nearby noncoincident cuts within spacing.
  // Saturated counts use the authoritative buckets until the next rebuild.
  vector<unsigned char> crossingCuts;
  int xLayer = 0, yLayer = 0;
  int crossingState(int x, int y) const {
    if (crossingCuts.empty() || !onTrack(xLayer, x) || !onTrack(yLayer, y))
      return -1;
    return crossingCuts[size_t(trackIdx(xLayer, x)) * TRK[yLayer].size() + trackIdx(yLayer, y)];
  }
  void updateCrossings(int x, int y, int change, bool exactPresent) {
    updateCrossings(x, y, change, exactPresent, [](int) { return true; });
  }
  // owns(x) selects the crossing columns this caller may write.
  template <class Owns> void updateCrossings(int x, int y, int change, bool exactPresent, Owns owns) {
    if (crossingCuts.empty())
      return;
    const auto &xs = TRK[xLayer], &ys = TRK[yLayer];
    // Distinct V2 cuts on crossing M2/M3 tracks are already one legal
    // pitch apart. Off-grid cuts still use the full spacing footprint.
    if (k == 1 && onTrack(xLayer, x) && onTrack(yLayer, y) && regularV2) {
      if (!owns(x))
        return;
      auto &bits = crossingCuts[size_t(trackIdx(xLayer, x)) * ys.size() + trackIdx(yLayer, y)];
      bits = (bits & 127) | (exactPresent ? 128 : 0);
      return;
    }
    int iy0 = lowerTrackIndex(yLayer, y - D);
    for (int ix = lowerTrackIndex(xLayer, x - D); ix < int(xs.size()) && xs[ix] <= x + D; ++ix)
      if (owns(xs[ix]))
      for (int iy = iy0; iy < int(ys.size()) && ys[iy] <= y + D; ++iy) {
        auto &bits = crossingCuts[size_t(ix) * ys.size() + iy];
        if (xs[ix] == x && ys[iy] == y)
          bits = (bits & 127) | (exactPresent ? 128 : 0);
        else if ((bits & 127) != 127 && (rule::anyWideLanding ? rule::cutConflict(k, xs[ix] - x, ys[iy] - y)
                                                               : spacing.conflict(xs[ix] - x, ys[iy] - y)))
          bits += change;
      }
  }
  void clearCuts() {
    cells.clearBuckets();
    fill(crossingCuts.begin(), crossingCuts.end(), 0);
  }
  bool regularV2 = false;
  void init(int k_) {
    k = k_;
    exclusions.clear();
    excludedCrossings.clear();
    exclusionsSorted = false;
    exclusionBoxes.clear();
    c = CI[k].c;
    s = CI[k].s;
    spacing = rule::cutSpacingOf(k);
    D = c + max(s, rule::cutDiagonalSpacing[k] * KS);
    if (rule::countsAdjacentCuts(k))
      D = max(D, c + rule::adjacentWithin[k] * KS);
    grids = this - k;
    for (int side : {0, 1}) {
      int l = k - 1 + side, other = k - 1 + 2 * side;
      auto &sh2 = shared[side];
      sh2 = {};
      if (l < 0 || l >= NL || other < 0 || other >= NL)
        continue;
      sh2.layer = l;
      sh2.other = other;
      sh2.pad = side ? rule::upperPad[k] : rule::lowerPad[k];
      sh2.span = side ? rule::upperCross[k] : rule::lowerCross[k];
      sh2.otherPad = side ? rule::lowerPad[other] : rule::upperPad[other];
      sh2.otherSpan = side ? rule::lowerCross[other] : rule::upperCross[other];
      sh2.wide = max(sh2.span, sh2.otherSpan) > rule::halfWidth[l];
      sh2.reach = (max(sh2.pad + sh2.otherPad, sh2.span + sh2.otherSpan) + rule::parallelSpacing[l]) * KS;
    }
    // Landings wider than the wire reach neighbouring tracks (cutConflict).
    for (int l : {k - 1, k})
      if (l >= 0 && l < NL) {
        int pad = l == k ? rule::upperPad[k] : rule::lowerPad[k], span = l == k ? rule::upperCross[k] : rule::lowerCross[k];
        if (span > rule::halfWidth[l])
          D = max(D, (2 * max(pad, span) + rule::parallelSpacing[l]) * KS);
      }
    // A query spans at most two neighboring cells per dimension. Coarser
    // buckets avoid allocating tens of millions of empty vectors on a large die.
    sh = k <= 2 ? 10 : 11;
    while ((1 << sh) < D)
      ++sh;
    nx = (DIEX >> sh) + 2;
    ny = (DIEY >> sh) + 2;
    cells.reset((size_t)nx * ny);
    crossingCuts.clear();
    if (k) {
      xLayer = LI[k].vert ? k : k - 1;
      yLayer = LI[k].vert ? k - 1 : k;
      auto &xs = TRK[xLayer], &ys = TRK[yLayer];
      size_t count = xs.size() * ys.size();
      if (count <= size_t(128) * 1024 * 1024)
        crossingCuts.assign(count, 0);
      auto tooClose = [&](int a, int b) { return b - a < D; };
      regularV2 = k == 1 && adjacent_find(xs.begin(), xs.end(), tooClose) == xs.end() &&
                  adjacent_find(ys.begin(), ys.end(), tooClose) == ys.end();
    }
  }
  inline bool conflict1(const CutRec &r, int x, int y) const {
    int dx = abs(r.x - x), dy = abs(r.y - y);
    if (dx == 0 && dy == 0)
      return false;
    return rule::anyWideLanding ? rule::cutConflict(k, dx, dy) : spacing.conflict(dx, dy);
  }
  rule::CutSpacing spacing{}; // set by init
  // 0 ok (new), 1 ok (identical own via exists), -1 conflict
  int check(int x, int y, int net) const {
    if (excluded(x, y) || (rule::anyWideLanding && sharedConflict(x, y, net)) ||
        (rule::landingReaches[k] && !wideLandingsFree(k, x, y, net)))
      return -1;
    // DRT selects a fixed lead cut alone: no landing notch to it.
    if (rule::anyWideLanding && net >= 0 && net < int(NETS.size()))
      for (const auto &c : NETS[net].leadCuts)
        if (rule::landingNotch(k, c.k, c.x - x, c.y - y))
          return -1;
    int state = crossingState(x, y);
    if (state >= 0 && (state & 127) != 127) {
      if (state & 127)
        return -1;
      if (!state)
        return 0;
      int result = 0;
      for (const auto &r : cells[size_t(x >> sh) * ny + (y >> sh)])
        if (r.x == x && r.y == y) {
          if (r.net != net)
            return -1;
          result |= !r.provisional;
        }
      return result;
    }
    if (rule::countsAdjacentCuts(k))
      return checkAdjacent(x, y, net);
    int i0 = max(0, (x - D) >> sh), i1 = min(nx - 1, (x + D) >> sh);
    int j0 = max(0, (y - D) >> sh), j1 = min(ny - 1, (y + D) >> sh);
    int res = 0;
    for (int i = i0; i <= i1; i++)
      for (int j = j0; j <= j1; j++)
        for (const CutRec &r : cells[(size_t)i * ny + j]) {
          if (r.x == x && r.y == y) {
            if (r.net != net)
              return -1;
            if (!r.provisional)
              res = 1;
          } else if (conflict1(r, x, y))
            return -1;
        }
    return res;
  }
  // Distinct cut positions within the ADJACENTCUTS distance of (x, y).
  template <class F> void nearbyCuts(int x, int y, F visit) const {
    int i0 = max(0, (x - D) >> sh), i1 = min(nx - 1, (x + D) >> sh);
    int j0 = max(0, (y - D) >> sh), j1 = min(ny - 1, (y + D) >> sh);
    vector<pair<int, int>> seen;
    for (int i = i0; i <= i1; i++)
      for (int j = j0; j <= j1; j++)
        for (const CutRec &r : cells[(size_t)i * ny + j])
          if ((r.x != x || r.y != y) && rule::cutsCloser(k, r.x - x, r.y - y, rule::adjacentWithin[k]) &&
              find(seen.begin(), seen.end(), pair{r.x, r.y}) == seen.end()) {
            seen.push_back({r.x, r.y});
            visit(r);
          }
  }
  // The plain spacing to every cut; the ADJACENTCUTS spacing between a cut
  // with n or more neighbours within the distance and those neighbours,
  // for the new cut and for each neighbour it gains.
  int checkAdjacent(int x, int y, int net) const {
    int res = 0;
    bool conflict = false;
    vector<CutRec> near;
    nearbyCuts(x, y, [&](const CutRec &r) { near.push_back(r); });
    int i0 = max(0, (x - D) >> sh), i1 = min(nx - 1, (x + D) >> sh);
    int j0 = max(0, (y - D) >> sh), j1 = min(ny - 1, (y + D) >> sh);
    for (int i = i0; i <= i1 && !conflict; i++)
      for (int j = j0; j <= j1; j++)
        for (const CutRec &r : cells[(size_t)i * ny + j])
          if (r.x == x && r.y == y) {
            if (r.net != net)
              return -1;
            if (!r.provisional)
              res = 1;
          } else if (rule::cutsCloser(k, r.x - x, r.y - y, rule::plainCutSpacing[k]))
            return -1;
    auto close = [&](int ax, int ay, int bx, int by) {
      return rule::cutsCloser(k, ax - bx, ay - by, rule::adjacentSpacing[k]);
    };
    const int n = rule::adjacentCount[k];
    for (const auto &q : near) {
      if (int(near.size()) >= n && close(q.x, q.y, x, y))
        return -1;
      int count = 1; // the new cut
      bool tight = close(q.x, q.y, x, y);
      nearbyCuts(q.x, q.y, [&](const CutRec &r) {
        if (r.x != x || r.y != y) {
          ++count;
          tight |= close(q.x, q.y, r.x, r.y);
        }
      });
      if (count >= n && tight)
        return -1;
    }
    return res;
  }
  // The cut alone, for a caller that places its wide landings in OCC itself.
  void place(int x, int y, int net, bool provisional = false) {
    cells.write((size_t)(x >> sh) * ny + (y >> sh)).push_back({x, y, net, provisional});
    updateCrossings(x, y, 1, true);
  }
  // The cut and the occupancy of its wide landings on layers k - 1 and k.
  void add(int x, int y, int net, bool provisional = false) {
    place(x, y, net, provisional);
    wideLandings(k, x, y, net, true);
  }
  void del(int x, int y, int net, bool provisional = false) {
    auto &v = cells.write((size_t)(x >> sh) * ny + (y >> sh));
    for (size_t i = 0; i < v.size(); i++)
      if (v[i].x == x && v[i].y == y && v[i].net == net && v[i].provisional == provisional) {
        v[i] = v.back();
        v.pop_back();
        if (!crossingCuts.empty()) {
          bool present = any_of(v.begin(), v.end(), [&](CutRec r) { return r.x == x && r.y == y; });
          updateCrossings(x, y, -1, present);
        }
        wideLandings(k, x, y, net, false);
        return;
      }
  }
};

inline Occ OCC[NLMAX];
inline CutGrid CUT[NLMAX];
template <class F> void wideLandingTracks(int k, int x, int y, F visit) {
  if (!rule::landingReaches[k])
    return;
  for (int l : {k - 1, k}) {
    int reach = l < 0 || l >= NL ? 0 : (l == k ? rule::upperReach[k] : rule::lowerReach[k]) * KS;
    if (!reach)
      continue;
    int t = rule::tracksAlongX[l] ? x : y, a = rule::tracksAlongX[l] ? y : x;
    int pad = (l == k ? rule::upperPad[k] : rule::lowerPad[k]) * KS;
    // On a track: that track, then the tracks within reach on each side.
    // Off a track (a macro port's midline): only the real tracks within
    // reach on each side, starting from the nearest one.
    bool on = onTrack(l, t);
    if (on && !visit(l, t, a - pad, a + pad))
      return;
    for (int d : {-1, 1})
      for (int nt = on ? trackStep(l, t, d) : d < 0 ? trackFloor(l, t) : trackCeil(l, t);
           onTrack(l, nt) && abs(nt - t) < reach; nt = trackStep(l, nt, d))
        if (!visit(l, nt, a - pad, a + pad))
          return;
  }
}
inline void wideLandings(int k, int x, int y, int net, bool add) {
  if (net < 0)
    return;
  wideLandingTracks(k, x, y, [&](int l, int t, int lo, int hi) {
    if (add)
      OCC[l].add(t, lo, hi, net);
    else
      OCC[l].del(t, lo, hi, net);
    return true;
  });
}
inline bool wideLandingsFree(int k, int x, int y, int net) {
  bool free = true;
  wideLandingTracks(k, x, y, [&](int l, int t, int lo, int hi) {
    free = OCC[l].isFree(t, lo, hi, net);
    // Own wires on the next tracks cannot touch it: same-net spacing.
    if (free && net >= 0 && net < int(NETS.size()) && t != (rule::tracksAlongX[l] ? x : y))
      for (const auto &s : NETS[net].segs)
        free &= !(s.L == l && s.t == t && s.a - LI[l].pad < hi + LI[l].S && s.b + LI[l].pad > lo - LI[l].S);
    return free;
  });
  return free;
}
