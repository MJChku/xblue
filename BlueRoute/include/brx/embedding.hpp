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

// Terminal access points by routing layer and track index: (along, net):
// pin access on layer 0 and IO landings on their layer. Wrong-way jogs
// and the runs they lead to keep clear of other nets' access points, so
// they never close a pin that is still to be connected.
inline vector<vector<pair<int, int>>> accessAlong[NLMAX];
inline void indexAccess() {
  // Only wrong-way jogs read it.
  bool jogs = false;
  for (int l = 0; l < NL; ++l)
    jogs |= rule::wrongWayJogs[l];
  for (int l = 0; l < NL; ++l)
    accessAlong[l].assign(jogs ? TRK[l].size() : 0, {});
  if (!jogs)
    return;
  for (int id = 0; id < int(NETS.size()); ++id)
    for (const auto &term : NETS[id].terms) {
      if (term.ioL >= 0 && onTrack(term.ioL, term.iot))
        accessAlong[term.ioL][trackIdx(term.ioL, term.iot)].push_back({term.ioa, id});
      for (auto c : term.acc)
        if (onTrack(0, c.x))
          accessAlong[0][trackIdx(0, c.x)].push_back({c.y, id});
    }
  for (int l = 0; l < NL; ++l)
    for (auto &v : accessAlong[l])
      sort(v.begin(), v.end());
}
// Room a pin keeps along its track to leave it for the next layer.
inline int accessRoom(int L) { return 2 * LI[L].pad + LI[L].S + (L + 1 < NL ? LI[L + 1].tp : 0); }
inline bool clearOfAccess(int L, int t, int lo, int hi, int net) {
  if (accessAlong[L].empty() || !onTrack(L, t))
    return true;
  const auto &v = accessAlong[L][trackIdx(L, t)];
  int reach = accessRoom(L);
  for (auto it = lower_bound(v.begin(), v.end(), make_pair(lo - reach, INT_MIN)); it != v.end() && it->first <= hi + reach; ++it)
    if (it->second != net)
      return false;
  return true;
}
// Clip a reach [rl, rh] from along a on track t short of other nets' access points.
inline void clipAtAccess(int L, int t, int a, int net, int &rl, int &rh) {
  if (accessAlong[L].empty() || !onTrack(L, t))
    return;
  const auto &v = accessAlong[L][trackIdx(L, t)];
  int reach = accessRoom(L) + LI[L].pad; // the run's metal ends a pad beyond it
  for (auto it = lower_bound(v.begin(), v.end(), make_pair(a, INT_MIN)); it != v.end() && it->first - reach < rh; ++it)
    if (it->second != net) {
      rh = max(a, it->first - reach);
      break;
    }
  for (auto it = lower_bound(v.begin(), v.end(), make_pair(a, INT_MIN)); it != v.begin();) {
    --it;
    if (it->first + reach <= rl)
      break;
    if (it->second != net) {
      rl = min(a, it->first + reach);
      break;
    }
  }
}
// Tracks the current net's wire takes (ndrTracks; 1 under the default rule).
inline thread_local int gNdrTracks = 1;
inline thread_local bool gClk = false; // clock/enable/critical net: few vias, straight trunks
struct Searcher {
  int jl = -1; // clock nets: long runs on the two top-layer segments (jl-1, jl)
  const Req *R;
  const vector<int> *P;
  int k;
  int t[16];
  Via pv[16];
  int npv = 0;
  // Wrong-way jogs of segment j: it enters on track tin[j] = jT[j][0],
  // jog q at along jA[j][q] takes it from jT[j][q] to jT[j][q + 1], and it
  // leaves on t[j] = jT[j][jn[j]].
  int tin[16], jn[16], jA[16][jogMax], jT[16][jogMax + 1];
  // The target leg's lane: from (R->tt, R->at) through tnj jogs to track
  // tjt[tnj], which reaches [trl, trh]; lastJog when the path ends on it.
  int tnj = 0, tja[jogMax], tjt[jogMax + 1], trl = 0, trh = 0;
  bool lastJog = false;
  long long nodes = 0, budget = 0;
  int cap = 40;
  struct C {
    long long score;
    int v, rl, rh, lane = -1;
  };
  vector<C> cbuf[16];
  // Jog lanes of the candidates at each depth: n, along[jogMax], track[jogMax + 1].
  using Lane = array<int, 2 * jogMax + 2>;
  vector<Lane> lanes[16];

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
  [[gnu::always_inline]] bool cutOk(int kk, int x, int y) const {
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
  [[gnu::noinline]] bool segReach(int L, int v, int A, int E, int &rl, int &rh) const {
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
    lanes[j].clear();
    bool v = LI[Lj].vert;
    int prev = (j >= 2) ? t[j - 2] : (v ? R->sx : R->sy);
    int end = v ? R->ex : R->ey;
    int lo = min(prev, end), hi = max(prev, end);
    int clo, chi, pref;
    if (j == k && R->kind == 0 && tnj) {
      // Plain end on the target track, else the jogged target lane.
      int E = endAlong(j);
      for (int pass = 0; pass < 2; ++pass) {
        int val = pass ? tjt[tnj] : R->tt;
        if (val < rlo || val > rhi)
          continue;
        int x, y;
        viaPt(Lp, t[j - 1], val, x, y);
        if (!cutOk(max(Lp, Lj), x, y))
          continue;
        int rl, rh;
        if (pass ? (t[j - 1] < trl || t[j - 1] > trh)
                 : (!segReach(Lj, val, t[j - 1], E, rl, rh) || E < rl || E > rh))
          continue;
        t[j] = tin[j] = val;
        jn[j] = 0;
        lastJog = pass;
        return true;
      }
      return false;
    }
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
      // A middle segment that falls short may jog around its blocker.
      if (shortfall && j < k && jogEnable && jogMiddle && rule::wrongWayJogs[Lj] && nodes <= budget) {
        int l2 = rl, h2 = rh, n, A[jogMax], T[jogMax + 1];
        if (jogLane(Lj, val, t[j - 1], E, v ? R->ex : R->ey, l2, h2, n, A, T)) {
          long long rest = max({l2 - E, E - h2, 0});
          if (rest < shortfall) {
            Lane ln{};
            ln[0] = n;
            for (int q = 0; q < n; ++q)
              ln[1 + q] = A[q];
            for (int q = 0; q <= n; ++q)
              ln[1 + jogMax + q] = T[q];
            lanes[j].push_back(ln);
            result = {lowerScore(val) + rest * 2 + n * 2LL * LI[Lj].tp, val, l2, h2, int(lanes[j].size()) - 1};
          }
        }
      }
      return true;
    };
    auto descend = [&](C c) {
      tin[j] = t[j] = c.v;
      jn[j] = 0;
      if (c.lane >= 0) {
        const Lane &ln = lanes[j][c.lane];
        jn[j] = ln[0];
        for (int q = 0; q < jn[j]; ++q)
          jA[j][q] = ln[1 + q];
        for (int q = 0; q <= jn[j]; ++q)
          jT[j][q] = ln[1 + jogMax + q];
        t[j] = jT[j][jn[j]];
      }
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
  // Extend a leg's reach from (t0, a0) towards along E with wrong-way jogs
  // around what blocks it. Each jog leaves the current track at the
  // farthest along it reaches (on the manufacturing grid) and crosses at
  // most jogSpan tracks, towards cross coordinate goal first, onto the
  // track that then reaches farthest. The crossed tracks keep the jog's
  // spacing around its pad. [rl, rh] becomes the reach on the last track,
  // on the far side of its jog; n jogs, jog q at along A[q] from track
  // T[q] to T[q + 1].
  bool jogLane(int L, int t0, int a0, int E, int goal, int &rl, int &rh, int &n, int *A, int *T) {
    int dir = E > a0 ? 1 : E < a0 ? -1 : 0;
    n = 0;
    T[0] = t0;
    if (!dir)
      return false;
    bool v = LI[L].vert;
    int clo = v ? R->wx0 : R->wy0, chi = v ? R->wx1 : R->wy1;
    int P = LI[L].pad, extra = max(0, rule::jogGap[L] * KS - LI[L].S), step = 2 * P + LI[L].S;
    int cur = t0, lo = rl, hi = rh;
    // A jog stops short of other nets' pins on its track: they keep room.
    clipAtAccess(L, cur, a0, R->net, lo, hi);
    while (n < jogMax) {
      int a = dir > 0 ? hi : lo;
      if (dir > 0 ? a >= E : a <= E)
        break;
      // The jog's edges lie on the manufacturing grid: pull it back
      // towards the start onto the grid.
      const int g = GRID * KS;
      a = dir > 0 ? int(floor(double(a) / g)) * g : int(ceil(double(a) / g)) * g;
      if (n ? (dir > 0 ? a <= A[n - 1] : a >= A[n - 1]) : (dir > 0 ? a < a0 : a > a0))
        break;
      int side = goal > cur ? 1 : goal < cur ? -1 : 1;
      int best = INT_MIN, bestLo = 0, bestHi = 0;
      long long bestGain = step;
      for (int span = 1; span <= jogSpan; ++span)
        for (int d : {side * span, -side * span}) {
          int nt = trackStep(L, cur, d);
          if (!onTrack(L, nt) || nt < clo || nt > chi)
            continue;
          bool clear = true;
          for (int q = 1; q <= span && clear; ++q) {
            int tr = trackStep(L, cur, d > 0 ? q : -q);
            clear = OCC[L].isFree(tr, a - P - extra, a + P + extra, R->net) &&
                    clearOfAccess(L, tr, a - P, a + P, R->net);
          }
          if (!clear)
            continue;
          int l2, h2;
          if (!segReach(L, nt, a, E, l2, h2))
            continue;
          clipAtAccess(L, nt, a, R->net, l2, h2);
          long long gain = dir > 0 ? (long long)h2 - a : (long long)a - l2;
          if (gain > bestGain) {
            bestGain = gain;
            best = nt;
            bestLo = l2;
            bestHi = h2;
          }
        }
      if (best == INT_MIN)
        break;
      A[n] = a;
      T[++n] = best;
      cur = best;
      lo = dir > 0 ? a : bestLo;
      hi = dir > 0 ? bestHi : a;
    }
    if (!n)
      return false;
    rl = lo;
    rh = hi;
    return true;
  }
  // A single-layer path on layer L from (t0, a0) to the point target
  // (tt, at): up to jogMax wrong-way jogs of at most jogSpan tracks each,
  // stepping onto the target track or around what blocks a track; no via.
  // Fewest jogs first. The path is emitted as the one-segment plan {L}.
  bool jogDirect(const Req &r, int L) {
    query = newQuery();
    R = &r;
    k = 0;
    tnj = 0;
    lastJog = false;
    jn[0] = 0;
    t[0] = tin[0] = r.t0;
    if (!jogEnable || !rule::wrongWayJogs[L] || r.kind != 0 || r.Lt != L || r.a0 == r.at)
      return false;
    int pitch = rule::pitch[L] * KS;
    if (abs(r.tt - r.t0) > jogMax * jogSpan * pitch)
      return false;
    nodes = 0;
    for (int m = 1; m <= jogMax; ++m)
      if (walk(L, r.t0, r.a0, 0, m))
        return true;
    return false;
  }
  bool walk(int L, int cur, int pos, int n, int m) {
    if (++nodes > 400)
      return false;
    const Req &r = *R;
    int rl, rh;
    if (!segReach(L, cur, pos, r.at, rl, rh))
      return false;
    clipAtAccess(L, cur, pos, r.net, rl, rh);
    if (cur == r.tt && n && r.at >= rl && r.at <= rh) {
      jn[0] = n;
      t[0] = cur;
      return true;
    }
    int pitch = rule::pitch[L] * KS, left = m - n;
    if (!left || abs(r.tt - cur) > left * jogSpan * pitch)
      return false;
    int dir = r.at > pos ? 1 : -1;
    const int g = GRID * KS, P = LI[L].pad, extra = max(0, rule::jogGap[L] * KS - LI[L].S);
    // Consecutive jogs keep the jog spacing between their pads.
    int stepA = int(ceil(double(2 * P + max(LI[L].S, rule::jogGap[L] * KS)) / g)) * g;
    // Jog positions: the frontier, one step before it, and next to here.
    int far = dir > 0 ? min(rh, r.at) : max(rl, r.at);
    far = dir > 0 ? int(floor(double(far) / g)) * g : int(ceil(double(far) / g)) * g;
    int nearA = dir > 0 ? int(ceil(double(pos + (n ? stepA : 0)) / g)) * g
                        : int(floor(double(pos - (n ? stepA : 0)) / g)) * g;
    int cands[3] = {far, far - dir * stepA, nearA}, nc = 0, as[3];
    for (int a : cands) {
      if (dir > 0 ? (a < nearA || a > far) : (a > nearA || a < far))
        continue;
      if (find(as, as + nc, a) == as + nc)
        as[nc++] = a;
    }
    for (int ci = 0; ci < nc; ++ci) {
      int a = as[ci];
      int order[2 * jogSpan], no = 0;
      for (int span = 1; span <= jogSpan; ++span)
        for (int d : {span, -span})
          order[no++] = d;
      stable_sort(order, order + no, [&](int x, int y) {
        return abs(trackStep(L, cur, x) - r.tt) < abs(trackStep(L, cur, y) - r.tt);
      });
      for (int oi = 0; oi < no; ++oi) {
        int d = order[oi], nt = trackStep(L, cur, d);
        if (!onTrack(L, nt) || abs(r.tt - nt) > (left - 1) * jogSpan * pitch)
          continue;
        bool clear = true;
        for (int q = 1; q < abs(d) && clear; ++q) {
          int tr = trackStep(L, cur, d > 0 ? q : -q);
          clear = OCC[L].isFree(tr, a - P - extra, a + P + extra, r.net) && clearOfAccess(L, tr, a - P, a + P, r.net);
        }
        if (!clear)
          continue;
        jA[0][n] = a;
        jT[0][n + 1] = nt;
        if (walk(L, nt, a, n + 1, m))
          return true;
      }
    }
    return false;
  }
  // The found path as runs, wrong-way jogs (each after the run it leaves)
  // and cuts.
  template <class Run, class JogF, class Cut>
  void emit(const Req &r, const vector<int> &plan, Run run, JogF jog, Cut cut) const {
    int k = (int)plan.size() - 1;
    auto seg = [&](int L, int tr, int a, int b) { run(Seg{L, tr, min(a, b), max(a, b)}); };
    auto wj = [&](int L, int a, int from, int to) { jog(Jog{L, a, min(from, to), max(from, to)}); };
    for (int i = 0; i <= k; i++) {
      int L = plan[i];
      int A = i == 0 ? r.a0 : t[i - 1];
      bool tail = i == k && k > 0 && r.kind == 0 && lastJog;
      int next = i < k ? tin[i + 1] : 0;
      int B = i == k ? (r.kind == 0 ? (tail ? tja[tnj - 1] : r.at) : r.tt) : next;
      // The segment's own jogs from the track it enters on.
      int cur = tin[i];
      for (int q = 0; q < jn[i]; ++q) {
        seg(L, cur, A, jA[i][q]);
        wj(L, jA[i][q], cur, jT[i][q + 1]);
        cur = jT[i][q + 1];
        A = jA[i][q];
      }
      seg(L, t[i], A, B);
      // The target leg's lane, back from its last track to the target.
      for (int q = tail ? tnj - 1 : -1; q >= 0; --q) {
        seg(L, tjt[q], tja[q], q ? tja[q - 1] : r.at);
        wj(L, tja[q], tjt[q + 1], tjt[q]);
      }
      if (i < k) {
        int x, y;
        viaPt(L, t[i], next, x, y);
        cut(max(L, plan[i + 1]), x, y);
      }
    }
    if (r.kind == 1) {
      int x, y;
      viaPt(plan[k], t[k], r.tt, x, y);
      cut(max(plan[k], r.Lt), x, y);
    }
  }
  template <class Run, class Cut>
  static void emitPlain(const Req &r, const vector<int> &plan, const int *t, Run run, Cut cut) {
    int k = (int)plan.size() - 1;
    for (int i = 0; i <= k; i++) {
      int L = plan[i], A = i == 0 ? r.a0 : t[i - 1];
      int B = i == k ? (r.kind == 0 ? r.at : r.tt) : t[i + 1];
      run(Seg{L, t[i], min(A, B), max(A, B)});
      if (i < k) {
        int x, y;
        viaPt(L, t[i], t[i + 1], x, y);
        cut(max(L, plan[i + 1]), x, y);
      }
    }
    if (r.kind == 1) {
      int x, y;
      viaPt(plan[k], t[k], r.tt, x, y);
      cut(max(plan[k], r.Lt), x, y);
    }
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
    jn[0] = 0;
    t[0] = tin[0] = r.t0;
    // The target leg may jog too: its lane from the target towards the start.
    tnj = 0;
    lastJog = false;
    if (k > 0 && r.kind == 0 && jogEnable && jogEnds && rule::wrongWayJogs[plan[k]]) {
      int L = plan[k], E = LI[L].vert ? r.sy : r.sx, tl, th;
      if (segReach(L, r.tt, r.at, E, tl, th) && !(E >= tl && E <= th) &&
          jogLane(L, r.tt, r.at, E, LI[L].vert ? r.sx : r.sy, tl, th, tnj, tja, tjt)) {
        trl = tl;
        trh = th;
      } else
        tnj = 0;
    }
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
    if (dfs(1, rl, rh))
      return true;
    // Jogs only where the straight first segment falls short of its end.
    int E = endAlong(0);
    if (!jogEnable || !jogEnds || !rule::wrongWayJogs[plan[0]] || nodes > budget || (E >= rl && E <= rh) ||
        !jogLane(plan[0], r.t0, r.a0, E, LI[plan[0]].vert ? r.ex : r.ey, rl, rh, jn[0], jA[0], jT[0]))
      return false;
    t[0] = jT[0][jn[0]];
    if (dfs(1, rl, rh))
      return true;
    jn[0] = 0;
    t[0] = r.t0;
    return false;
  }
};

const vector<vector<int>> &layerPlans(int from, int kind, int to, long long distance);
