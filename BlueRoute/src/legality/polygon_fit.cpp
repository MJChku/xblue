// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/fixed_tips.hpp"
#include "brx/nearby.hpp"
#include "brx/polygon_fit.hpp"

namespace brx {
// Every split of the missing area between the ends is considered. Grow a
// facing end one nm into positive overlap. Revisit the joint patch until its
// polygons stop changing, since an extension can face another proposed run.
bool fitPolygon(int id, Seg &s, const View &view, bool respectReservations, pair<int, int> *inspected,
                const pair<int, int> *limitSpan) {
  auto &layer = LI[s.L];
  if (!onTrack(s.L, s.t) || s.a > s.b)
    return false;
  const int low = (s.a - layer.pad) / KS * KS, high = (s.b + layer.pad + KS - 1) / KS * KS;
  const int minLength = asap7::minLengthNm[s.L] * KS, deficit = max(0, minLength - high + low);
  const int corner = asap7::cornerNm[s.L] * KS, limit = layer.vert ? DIEY : DIEX;
  auto fragments = facingPads(s.L, s.t, id, view);
  int best = INT_MAX;
  Seg chosen = s;
  for (int left = 0; left <= deficit; left += KS) {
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
        if (v.net == haloOwner(id) || (!respectReservations && isHalo(v.net)))
          return true;
        if (v.net != fixedOwner(id))
          return false;
        if (v.hi < lo)
          nextLo = min(nextLo, v.hi);
        if (v.lo > hi)
          nextHi = max(nextHi, v.lo);
        return true;
      }, id);
      if (!free)
        break;
      const int overlap = asap7::minimumOverlap(s.L), radius = max(corner, overlap);
      auto neighbor = [&](Iv v) {
        if (!v.physical || isHalo(v.net))
          return true;
        if (overlap && v.net >= 0 && v.hi - v.lo >= overlap &&
            asap7::shortOverlap(s.L, lo, hi, v.lo, v.hi)) {
          if (lo > v.lo)
            nextLo = min(nextLo, v.hi - overlap);
          if (hi < v.hi)
            nextHi = max(nextHi, v.lo + overlap);
        }
        if (asap7::facingEnds(lo - v.hi, s.L))
          nextLo = min(nextLo, v.hi - max(KS, overlap));
        if (asap7::facingEnds(v.lo - hi, s.L))
          nextHi = max(nextHi, v.lo + max(KS, overlap));
        return true;
      };
      for (int side : {-1, 1}) {
        int track = trackStep(s.L, s.t, side);
        if (abs(track - s.t) != asap7::pitchNm[s.L] * KS)
          continue;
        if (hi - lo <= 2 * radius)
          allNearby(view, s.L, track, lo - radius, hi + radius, neighbor);
        else {
          allNearby(view, s.L, track, lo - radius, lo + radius, neighbor);
          allNearby(view, s.L, track, hi - radius, hi + radius, neighbor);
        }
      }
      for (auto p : fragments) {
        if (asap7::shortSideKeepout(s.L, p.low, p.high, lo / KS))
          nextLo = min(nextLo, (p.low - 32) * KS);
        if (asap7::shortSideKeepout(s.L, p.low, p.high, hi / KS))
          nextHi = max(nextHi, (p.high + 32) * KS);
        if (asap7::facingEnds(lo - p.high * KS, s.L))
          nextLo = min(nextLo, (p.high - 1) * KS);
        if (asap7::facingEnds(p.low * KS - hi, s.L))
          nextHi = max(nextHi, (p.low + 1) * KS);
      }
      if (nextLo == lo && nextHi == hi) {
        best = hi - lo;
        chosen = {s.L, s.t, lo + layer.pad, hi - layer.pad};
        break;
      }
      lo = nextLo;
      hi = nextHi;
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
