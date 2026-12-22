// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/layout.hpp"
struct Iv {
  int lo, hi, net;
};
const int BSH = 15; // 32768 DBU bins along a track; each bin sorted by lo
inline constexpr int R2C = 160, R2ADJ = 130;
inline bool r2on = false;
struct Occ {
  int L = 0, S = 0, nb = 0, tn = 0;
  vector<vector<Iv>> bins;
  // Imported wide/irregular shapes may project over fixed pins of other owners.
  bool overlappingFixed = false;
  void init(int L_, int alongMax) {
    overlappingFixed = false;
    L = L_;
    S = LI[L].S;
    tn = LI[L].tn;
    nb = (alongMax >> BSH) + 2;
    bins.assign((size_t)tn * nb, {});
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
      int b0 = bi(lo - C - (1 << BSH)), b1 = bi(hi + C);
      for (int b = b0; b <= b1; b++)
        for (const Iv &iv : bins[(size_t)tj * nb + b]) {
          if (iv.lo > hi + C)
            break;
          if (iv.net == net)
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
  void add(int t, int lo, int hi, int net) {
    if (!onTrack(L, t)) {
      fprintf(stderr, "BAD TRACK add L%d t%d [%d,%d] net %d\n", L, t, lo, hi, net);
      abort();
    }
    int ti = trackIdx(L, t);
    for (int b = bi(lo); b <= bi(hi); b++) {
      auto &v = bins[(size_t)ti * nb + b];
      v.insert(v.begin() + lb(v, lo), Iv{lo, hi, net});
    }
  }
  void del(int t, int lo, int hi, int net) {
    int ti = trackIdx(L, t);
    for (int b = bi(lo); b <= bi(hi); b++) {
      auto &v = bins[(size_t)ti * nb + b];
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
};
struct CutGrid {
  map<int, vector<pair<int, int>>> exclusions;
  bool excluded(int x, int y) const {
    if (exclusions.empty())
      return false;
    auto it = exclusions.find(LI[k].vert ? x : y);
    if (it == exclusions.end())
      return false;
    int a = LI[k].vert ? y : x;
    for (auto [lo, hi] : it->second)
      if (a >= lo && a <= hi)
        return true;
    return false;
  }
  int k = 0, c = 0, s = 0, nx = 0, ny = 0, sh = 10, D = 0;
  vector<vector<CutRec>> cells;
  void init(int k_) {
    k = k_;
    c = CI[k].c;
    s = CI[k].s;
    D = c + s;
    sh = k <= 3 ? 9 : (k <= 5 ? 10 : 11);
    if (k == 5)
      sh = 11;
    if (k == 3 || k == 4)
      sh = 10;
    nx = (DIEX >> sh) + 2;
    ny = (DIEY >> sh) + 2;
    cells.assign((size_t)nx * ny, {});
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
    int i0 = max(0, (x - D) >> sh), i1 = min(nx - 1, (x + D) >> sh);
    int j0 = max(0, (y - D) >> sh), j1 = min(ny - 1, (y + D) >> sh);
    int res = 0;
    for (int i = i0; i <= i1; i++)
      for (int j = j0; j <= j1; j++)
        for (const CutRec &r : cells[(size_t)i * ny + j]) {
          if (r.x == x && r.y == y) {
            if (r.net != net)
              return -1;
            res = 1;
          } else if (conflict1(r, x, y))
            return -1;
        }
    return res;
  }
  void add(int x, int y, int net) { cells[(size_t)(x >> sh) * ny + (y >> sh)].push_back({x, y, net}); }
  void del(int x, int y, int net) {
    auto &v = cells[(size_t)(x >> sh) * ny + (y >> sh)];
    for (size_t i = 0; i < v.size(); i++)
      if (v[i].x == x && v[i].y == y && v[i].net == net) {
        v[i] = v.back();
        v.pop_back();
        return;
      }
  }
};

inline Occ OCC[NL];
inline CutGrid CUT[NL];
