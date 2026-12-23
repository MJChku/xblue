// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/layout.hpp"
#include "brx/bucket_grid.hpp"
struct Iv {
  int lo, hi, net;
  bool physical = true; // false for clearance envelopes projected from fixed polygons
};
const int BSH = 12; // 4096 DBU bins along a track; each bin sorted by lo
inline constexpr int R2C = 160, R2ADJ = 130;
inline bool r2on = false;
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
  }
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
  bool isFree(int t, int lo, int hi, int net) const {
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
        // intervals of other nets are disjoint: only n1's own (nested) intervals can still reach further
        if (n1 == INT_MIN)
          n1 = iv.net;
        else if (iv.net != n1 && !overlappingFixed)
          break;
      }
    }
    return !r2on || r2ok(ti, t, lo, hi, net);
  }
  // R2 (RULES.md): on a one-pitch neighbour track, no other-net end may face ours with 0 <= d < C
  bool r2ok(int ti, int t, int lo, int hi, int net) const {
    int C = L < 2 ? R2C : 2 * R2C;
    for (int dt = -1; dt <= 1; dt += 2) {
      int tj = ti + dt;
      if (tj < 0 || tj >= tn)
        continue;
      if (abs(TRK[L][tj] - t) > R2ADJ * LI[L].tp / 100)
        continue; // not a true one-pitch neighbour
      int b0 = bi(lo - C), b1 = bi(hi + C);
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
  void add(int t, int lo, int hi, int net, bool physical = true) {
    if (!onTrack(L, t)) {
      fprintf(stderr, "BAD TRACK add L%d t%d [%d,%d] net %d\n", L, t, lo, hi, net);
      abort();
    }
    int ti = trackIdx(L, t);
    for (int b = bi(lo); b <= bi(hi); b++) {
      auto &v = bins.write((size_t)ti * nb + b);
      v.insert(v.begin() + lb(v, lo), Iv{lo, hi, net, physical});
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
  bool reach(int t, int A, int P, int net, int wlo, int whi, int &rlo, int &rhi) const {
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
    if (crossingCuts.empty())
      return;
    const auto &xs = TRK[xLayer], &ys = TRK[yLayer];
    // Distinct V2 cuts on crossing M2/M3 tracks are already one legal
    // pitch apart. Off-grid cuts still use the full spacing footprint.
    if (k == 1 && onTrack(xLayer, x) && onTrack(yLayer, y) && regularV2) {
      auto &bits = crossingCuts[size_t(trackIdx(xLayer, x)) * ys.size() + trackIdx(yLayer, y)];
      bits = (bits & 127) | (exactPresent ? 128 : 0);
      return;
    }
    int iy0 = lowerTrackIndex(yLayer, y - D);
    for (int ix = lowerTrackIndex(xLayer, x - D); ix < int(xs.size()) && xs[ix] <= x + D; ++ix)
      for (int iy = iy0; iy < int(ys.size()) && ys[iy] <= y + D; ++iy) {
        auto &bits = crossingCuts[size_t(ix) * ys.size() + iy];
        if (xs[ix] == x && ys[iy] == y)
          bits = (bits & 127) | (exactPresent ? 128 : 0);
        else if ((bits & 127) != 127 && asap7::cutConflict(k, xs[ix] - x, ys[iy] - y))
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
    D = c + (k == 0 ? 27 * KS : s);
    // A query spans at most two neighboring cells per dimension. Coarser
    // buckets avoid allocating tens of millions of empty vectors on a large die.
    sh = k <= 2 ? 10 : 11;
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
    return asap7::cutConflict(k, dx, dy);
  }
  // 0 ok (new), 1 ok (identical own via exists), -1 conflict
  int check(int x, int y, int net) const {
    if (excluded(x, y))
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
  void add(int x, int y, int net, bool provisional = false) {
    cells.write((size_t)(x >> sh) * ny + (y >> sh)).push_back({x, y, net, provisional});
    updateCrossings(x, y, 1, true);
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
        return;
      }
  }
};

inline Occ OCC[NL];
inline CutGrid CUT[NL];
