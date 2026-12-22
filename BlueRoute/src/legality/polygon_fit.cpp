// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/polygon_fit.hpp"

namespace brx {
// Every split of the missing area between the ends is considered. Grow a
// facing end one nm into positive overlap. Revisit the joint patch until its
// polygons stop changing, since an extension can face another proposed run.
bool fitPolygon(int id, Seg &s, const View &view, bool respectReservations) {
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
      int nextLo = lo, nextHi = hi;
      bool blocked = false;
      for (auto v : nearby(view, s.L, s.t, lo - layer.S + 1, hi + layer.S - 1)) {
        if (v.net == id || v.net == haloOwner(id) || (!respectReservations && isHalo(v.net)))
          continue; // canonical() merges own runs within R1.
        if (v.net != fixedOwner(id)) {
          blocked = true;
          break;
        }
        if (v.hi < lo)
          nextLo = min(nextLo, v.hi);
        if (v.lo > hi)
          nextHi = max(nextHi, v.lo);
      }
      if (blocked)
        break;
      for (int side : {-1, 1}) {
        int track = trackStep(s.L, s.t, side);
        if (abs(track - s.t) != asap7::pitchNm[s.L] * KS)
          continue;
        for (int edge : {lo, hi})
          for (auto v : nearby(view, s.L, track, edge - corner, edge + corner)) {
            if (isHalo(v.net))
              continue;
            if (asap7::facingEnds(lo - v.hi, s.L))
              nextLo = min(nextLo, v.hi - KS);
            if (asap7::facingEnds(v.lo - hi, s.L))
              nextHi = max(nextHi, v.lo + KS);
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
