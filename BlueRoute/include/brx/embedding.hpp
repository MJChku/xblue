// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/occupancy.hpp"
#include "brx/construction_policy.hpp"
struct Req {
  int net;
  int L0, t0, a0; // start point on layer L0 (track t0, along a0)
  int sx, sy;
  int kind;                       // 0 = point target, 1 = segment target
  int Lt, tt, at;                 // point: layer/track/along ; segment: layer/track
  int sa, sb;                     // segment span (along of target layer)
  int ex, ey;                     // ideal end point
  int wx0, wy0, wx1, wy1;         // window
  int W;                          // detour margin
  int gH = INT_MIN, gV = INT_MIN; // global plan: preferred row (H runs) / column (V runs)
};

inline thread_local bool gClk = false; // clock/enable/critical net: few vias, straight trunks
struct Searcher {
  int jl = -1; // clock nets: long runs on the two top-layer segments (jl-1, jl)
  const Req *R;
  const vector<int> *P;
  int k;
  int t[16];
  Via pv[16];
  int npv = 0;
  long long nodes = 0, budget = 0;
  int cap = 40;
  struct C {
    long long score;
    int v, rl, rh;
  };
  vector<C> cbuf[16];

  // Cache read-only board queries across the forward and reverse plans
  // for one attempted connection. Pending path cuts are checked separately.
  static uint64_t newQuery() {
    static thread_local uint64_t next = 0;
    return ++next;
  }
  uint64_t query = 0;
  static unsigned cacheSlot(int l, int x, int y) {
    return (x * 2654435761u + y * 2246822519u + l * 3266489917u) >> 23;
  }
  bool cutOk(int kk, int x, int y) const {
    struct Entry {
      uint64_t query;
      int k, x, y;
      bool free;
    };
    static thread_local Entry entries[512];
    auto &e = entries[cacheSlot(kk, x, y)];
    if (e.query != query || e.k != kk || e.x != x || e.y != y)
      e = {query, kk, x, y, CUT[kk].check(x, y, R->net) >= 0};
    if (!e.free)
      return false;
    const CutGrid &g = CUT[kk];
    for (int i = 0; i < npv; i++)
      if (pv[i].k == kk && g.conflict1({pv[i].x, pv[i].y, 0}, x, y))
        return false;
    return true;
  }
  static inline void viaPt(int La, int ta, int tb, int &x, int &y) {
    if (LI[La].vert) {
      x = ta;
      y = tb;
    } else {
      x = tb;
      y = ta;
    }
  }
  // reach of a segment on layer L, track v, starting at along A, limited to the useful range towards E
  inline bool segReach(int L, int v, int A, int E, int &rl, int &rh) const {
    bool vert = LI[L].vert;
    int wlo = vert ? R->wy0 : R->wx0, whi = vert ? R->wy1 : R->wx1;
    wlo = max(wlo, min(A, E) - R->W - 2 * LI[L].tp);
    whi = min(whi, max(A, E) + R->W + 2 * LI[L].tp);
    if (wlo > A)
      wlo = A;
    if (whi < A)
      whi = A;
    struct Entry {
      uint64_t query;
      int layer, track, start, low, high, rl, rh;
      bool free;
    };
    static thread_local Entry entries[512];
    auto &e = entries[cacheSlot(L, v, A)];
    if (e.query == query && e.layer == L && e.track == v && e.start == A) {
      // A blocked start is independent of the request window. A reach
      // stopped by metal also answers subsequent wider windows on that side.
      if (!e.free) {
        rl = wlo;
        rh = whi;
        return false;
      }
      if ((e.rl > e.low || wlo >= e.low) && (e.rh < e.high || whi <= e.high)) {
        rl = max(wlo, e.rl);
        rh = min(whi, e.rh);
        return true;
      }
    }
    bool free = OCC[L].reach(v, A, LI[L].pad, R->net, wlo, whi, rl, rh);
    e = {query, L, v, A, wlo, whi, rl, rh, free};
    return free;
  }
  // final along coordinate of segment j (towards the target)
  inline int endAlong(int j) const {
    const vector<int> &PL = *P;
    if (j == k)
      return R->kind == 0 ? R->at : R->tt;
    return LI[PL[j]].vert ? R->ey : R->ex;
  }
  // reach of seg j-1 = [rlo, rhi]; choose t[j]
  bool dfs(int j, int rlo, int rhi) {
    if (++nodes > budget)
      return false;
    const vector<int> &PL = *P;
    int Lp = PL[j - 1], Lj = PL[j];
    vector<C> &cb = cbuf[j];
    cb.clear();
    bool v = LI[Lj].vert;
    int prev = (j >= 2) ? t[j - 2] : (v ? R->sx : R->sy);
    int end = v ? R->ex : R->ey;
    int lo = min(prev, end), hi = max(prev, end);
    int clo, chi, pref;
    if (j == k && R->kind == 0) {
      clo = chi = pref = R->tt;
      if (R->tt < rlo || R->tt > rhi)
        return false;
    } else {
      clo = max(max(lo - R->W, v ? R->wx0 : R->wy0), rlo);
      chi = min(min(hi + R->W, v ? R->wx1 : R->wy1), rhi);
      if (j == k) {
        clo = max(clo, R->sa);
        chi = min(chi, R->sb);
      }
      if (clo > chi)
        return false;
      bool last = (j + 2 > k) || (j + 2 == k && R->kind == 0) || (jl >= 0 && (j == jl || j == jl + 1));
      pref = min(max(last ? end : prev, clo), chi);
      int g = v ? R->gV : R->gH;
      if (g != INT_MIN && j < k) {
        // global plan: this run's preferred row / column (may lie outside the direct box)
        clo = max(min(clo, g), max(v ? R->wx0 : R->wy0, rlo));
        chi = min(max(chi, g), min(v ? R->wx1 : R->wy1, rhi));
        if (clo > chi)
          return false;
        pref = min(max(g, clo), chi);
      }
    }
    int a = trackCeil(Lj, clo), b = trackFloor(Lj, chi);
    if (a > b)
      return false;
    int p0 = min(max(trackFloor(Lj, pref), a), b);
    int up = p0, dn = trackStep(Lj, p0, -1);
    int E = endAlong(j);
    int nlook = 0, lim = cap + 8;
    auto lowerScore = [&](int val) {
      long long outside = max({lo - val, val - hi, 0});
      return outside * 4 + llabs(val - pref);
    };
    auto evaluate = [&](int val, C &result) {
      int x, y;
      viaPt(Lp, t[j - 1], val, x, y);
      int kk = max(Lp, Lj);
      if (!cutOk(kk, x, y))
        return false;
      int rl, rh;
      if (!segReach(Lj, val, t[j - 1], E, rl, rh))
        return false;
      long long shortfall = max({rl - E, E - rh, 0});
      if (j == k) {
        if (shortfall)
          return false;
        if (R->kind == 1) {
          int x2, y2;
          viaPt(Lj, val, R->tt, x2, y2);
          pv[npv++] = {kk, x, y};
          bool ok = cutOk(max(Lj, R->Lt), x2, y2);
          --npv;
          if (!ok)
            return false;
        }
      }
      result = {lowerScore(val) + shortfall * 2, val, rl, rh};
      return true;
    };
    auto descend = [&](C c) {
      t[j] = c.v;
      if (j == k)
        return true;
      int x, y;
      viaPt(Lp, t[j - 1], c.v, x, y);
      pv[npv++] = {max(Lp, Lj), x, y};
      if (dfs(j + 1, c.rl, c.rh))
        return true;
      --npv;
      return false;
    };
    // The score before adding the nonnegative shortfall is convex. If
    // its unique best grid point reaches E, it must be first in the full
    // sorted list. Try that branch before scanning all alternative tracks.
    int ideal = clamp(clamp(pref, lo, hi), a, b);
    int left = clamp(trackFloor(Lj, ideal), a, b), right = clamp(trackCeil(Lj, ideal), a, b);
    int first = lowerScore(left) <= lowerScore(right) ? left : right;
    bool checked = (left == right || lowerScore(left) != lowerScore(right)) &&
                   abs(trackIdx(Lj, first) - trackIdx(Lj, p0)) < lim / 2;
    C initial{};
    bool feasible = checked && evaluate(first, initial);
    bool tried = feasible && initial.score == lowerScore(first);
    if (tried) {
      if (descend(initial))
        return true;
      if (nodes > budget)
        return false;
    }
    while ((up <= b || dn >= a) && nlook < lim) {
      for (int side = 0; side < 2; side++) {
        int val;
        if (side == 0) {
          if (up > b)
            continue;
          val = up;
          up = trackStep(Lj, up, 1);
          if (up < 0)
            up = INT_MAX / 2;
        } else {
          if (dn < a)
            continue;
          val = dn;
          dn = trackStep(Lj, dn, -1);
        }
        nlook++;
        if (checked && val == first) {
          if (feasible)
            cb.push_back(initial);
        } else {
          C candidate;
          if (evaluate(val, candidate))
            cb.push_back(candidate);
        }
      }
    }
    if (cb.empty())
      return false;
    sort(cb.begin(), cb.end(), [](const C &p, const C &q) { return p.score < q.score; });
    if ((int)cb.size() > cap)
      cb.resize(cap);
    for (auto c : cb) {
      if (tried && c.v == first)
        continue;
      if (descend(c))
        return true;
      if (nodes > budget)
        return false;
    }
    return false;
  }
  bool run(const Req &r, const vector<int> &plan, long long bud, uint64_t readQuery = 0) {
    query = readQuery ? readQuery : newQuery();
    R = &r;
    P = &plan;
    k = (int)plan.size() - 1;
    t[0] = r.t0;
    npv = 0;
    nodes = 0;
    budget = bud;
    cap = capOverride;
    jl = -1;
    if (gClk)
      jl = (int)(max_element(plan.begin(), plan.end()) - plan.begin());
    int rl, rh;
    if (!segReach(plan[0], r.t0, r.a0, endAlong(0), rl, rh))
      return false;
    if (k == 0) {
      int E = endAlong(0);
      if (E < rl || E > rh)
        return false;
      if (r.kind == 0)
        return r.t0 == r.tt;
      if (r.t0 < r.sa || r.t0 > r.sb)
        return false;
      int x, y;
      viaPt(plan[0], r.t0, r.tt, x, y);
      return cutOk(max(plan[0], r.Lt), x, y);
    }
    return dfs(1, rl, rh);
  }
};

const vector<vector<int>> &layerPlans(int from, int kind, int to, long long distance);
