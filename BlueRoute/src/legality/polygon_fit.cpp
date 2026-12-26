// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/fixed_tips.hpp"
#include "brx/nearby.hpp"
#include "brx/polygon_fit.hpp"

namespace brx {
// Every split of the missing area between the ends is considered. Grow a
// facing end one nm into positive overlap. Revisit the joint patch until its
// polygons stop changing, since an extension can face another proposed run.
bool jogPadsClear(int id, const Tree &t, const View &view) {
  // Two jogs of the net side by side across shared tracks keep the jog
  // spacing between their pads; on a layer that encloses no area, runs on
  // two shared tracks covering the gap between them close a ring. Their
  // wires themselves keep the spacing or form one shape narrower than wide
  // metal (jogWiresClear).
  auto covers = [&](int L, int tr, int lo, int hi) {
    vector<pair<int, int>> spans;
    for (const auto &s : t.runs)
      if (s.L == L && s.t == tr && s.b >= lo && s.a <= hi)
        spans.push_back({s.a, s.b});
    sort(spans.begin(), spans.end());
    int at = lo;
    for (auto [a, b] : spans)
      if (a <= at)
        at = max(at, b);
    return at >= hi;
  };
  if (!jogWiresClear(t.jogs))
    return false;
  for (size_t i = 0; i < t.jogs.size(); ++i)
    for (size_t j = i + 1; j < t.jogs.size(); ++j) {
      auto p = t.jogs[i], q = t.jogs[j];
      int gap = abs(p.a - q.a) - 2 * LI[p.L].pad;
      if (p.L == q.L && p.t1 <= q.t2 && q.t1 <= p.t2 && gap > 0 && gap < max(LI[p.L].S, rule::jogGap[p.L] * KS))
        return false;
      if (p.L == q.L && rule::enclosesNoArea[p.L] && gap > 0) {
        int closed = 0, lo = min(p.a, q.a), hi = max(p.a, q.a);
        for (int tr = max(p.t1, q.t1); onTrack(p.L, tr) && tr <= min(p.t2, q.t2); tr = trackStep(p.L, tr, 1))
          closed += covers(p.L, tr, lo, hi);
        if (closed >= 2)
          return false;
      }
    }
  bool clear = true;
  jogPads(t.runs, t.jogs, [&](int L, int tr, int lo, int hi) {
    int gap = max(LI[L].S, rule::jogGap[L] * KS);
    clear = clear && allNearby(view, L, tr, lo - gap + 1, hi + gap - 1, [&](Iv v) {
              return v.net == haloOwner(id) || v.net == fixedOwner(id);
            }, id);
  });
  return clear;
}
bool fitPolygon(int id, Seg &s, const View &view, bool respectReservations, pair<int, int> *inspected,
                const pair<int, int> *limitSpan) {
  auto &layer = LI[s.L];
  if (!onTrack(s.L, s.t) || s.a > s.b)
    return false;
  // Metal ends lie on the manufacturing grid: the writer snaps them outward.
  const int step = GRID * KS;
  auto down = [&](int v) { return (v >= 0 ? v / step : -((step - 1 - v) / step)) * step; };
  auto up = [&](int v) { return -down(-v); };
  const int low = GRID > 1 ? down(s.a - layer.pad) : (s.a - layer.pad) / KS * KS,
            high = GRID > 1 ? up(s.b + layer.pad) : (s.b + layer.pad + KS - 1) / KS * KS;
  // The net's own tree matters only for its jogs and wide landings here.
  const Tree *own = nullptr;
  if (rule::wideLanding[s.L] || rule::wrongWayJogs[s.L]) {
    if (auto it = view.candidate.find(id); it != view.candidate.end())
      own = &it->second;
    else if (auto it = view.base.find(id); it != view.base.end())
      own = &it->second;
    else if (id < int(layouts.size()))
      own = &layouts[id];
  }
  long long jogged = own && !own->jogs.empty() ? joggedLength(own->runs, own->jogs, s) : -1;
  static const vector<Via> noCuts;
  const int minLength = jogged >= 0 ? requiredLength(s.L, s.t, 0, 0, {})
                                    : requiredLength(s.L, s.t, low, high,
                                                     own ? own->cuts : rule::wideLanding[s.L] ? NETS[id].vias : noCuts),
            deficit = up(max(0LL, jogged >= 0 ? minLength - jogged : minLength - high + low));
  const int corner = rule::corner[s.L] * KS, limit = layer.vert ? DIEY : DIEX;
  auto fragments = facingPads(s.L, s.t, id, view);
  int best = INT_MAX;
  Seg chosen = s;
  for (int left = 0; left <= deficit; left += step) {
    int lo = low - left, hi = high + deficit - left;
    while (lo >= 0 && hi <= limit && hi - lo < best) {
      if (inspected) {
        inspected->first = min(inspected->first, lo);
        inspected->second = max(inspected->second, hi);
      }
      if (limitSpan && (lo < limitSpan->first || hi > limitSpan->second))
        return false;
      auto [nextLo, nextHi] = fitFixedEnds(s.L, s.t, lo, hi);
      bool free = allNearby(view, s.L, s.t, lo - layer.S + 1, hi + layer.S - 1, [&](Iv v) {
        if (v.net == haloOwner(id) || (!respectReservations && isHalo(v.net) && !v.hard))
          return true;
        if (v.net != fixedOwner(id))
          return false;
        if (v.hi < lo)
          nextLo = min(nextLo, v.hi);
        if (v.lo > hi)
          nextHi = max(nextHi, v.lo);
        return true;
      }, id);
      // An NDR net's metal keeps its rule to the other nets' metal.
      if (free && hardNdr(id))
        free = ndrFits(id, s.L, s.t, lo, hi, view);
      if (!free)
        break;
      const int overlap = rule::minimumOverlap(s.L), radius = max(corner, overlap);
      auto neighbor = [&](Iv v) {
        if (!v.physical || isHalo(v.net))
          return true;
        if (overlap && v.net >= 0 && v.hi - v.lo >= overlap &&
            rule::shortOverlap(s.L, lo, hi, v.lo, v.hi)) {
          if (lo > v.lo)
            nextLo = min(nextLo, v.hi - overlap);
          if (hi < v.hi)
            nextHi = max(nextHi, v.lo + overlap);
        }
        if (rule::facingEnds(lo - v.hi, s.L))
          nextLo = min(nextLo, v.hi - max(KS, overlap));
        if (rule::facingEnds(v.lo - hi, s.L))
          nextHi = max(nextHi, v.lo + max(KS, overlap));
        return true;
      };
      for (int side : {-1, 1}) {
        int track = trackStep(s.L, s.t, side);
        if (abs(track - s.t) != rule::pitch[s.L] * KS)
          continue;
        if (hi - lo <= 2 * radius)
          allNearby(view, s.L, track, lo - radius, hi + radius, neighbor);
        else {
          allNearby(view, s.L, track, lo - radius, lo + radius, neighbor);
          allNearby(view, s.L, track, hi - radius, hi + radius, neighbor);
        }
      }
      for (auto p : fragments) {
        if (rule::shortSideKeepout(s.L, p.low, p.high, lo / KS))
          nextLo = min(nextLo, (p.low - rule::keepoutSide[s.L]) * KS);
        if (rule::shortSideKeepout(s.L, p.low, p.high, hi / KS))
          nextHi = max(nextHi, (p.high + rule::keepoutSide[s.L]) * KS);
        if (rule::facingEnds(lo - p.high * KS, s.L))
          nextLo = min(nextLo, (p.high - 1) * KS);
        if (rule::facingEnds(p.low * KS - hi, s.L))
          nextHi = max(nextHi, (p.low + 1) * KS);
      }
      if (nextLo == lo && nextHi == hi) {
        best = hi - lo;
        chosen = {s.L, s.t, lo + layer.pad, hi - layer.pad};
        break;
      }
      lo = GRID > 1 ? down(nextLo) : nextLo;
      hi = GRID > 1 ? up(nextHi) : nextHi;
    }
    if (best == high - low + deficit)
      break;
  }
  if (best == INT_MAX)
    return false;
  s = chosen;
  return true;
}
} // namespace brx
