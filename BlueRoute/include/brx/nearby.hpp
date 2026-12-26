// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/refinement.hpp"

namespace brx {
// The next grid track beside track t on side `sign` (-1 if none).
inline int gridNeighbor(int l, int t, int sign) {
  const auto &v = TRK[l];
  auto it = sign > 0 ? upper_bound(v.begin(), v.end(), t) : lower_bound(v.begin(), v.end(), t);
  if (sign > 0 ? it == v.end() : it == v.begin())
    return -1;
  return sign > 0 ? *it : *prev(it);
}
inline pair<int, int> metalSpan(int l, Via cut) {
  int a = along(l, cut), pad = LI[l].pad;
  if (l == FLUSH && cut.k == FLUSH && cut.form != ViaForm::standard)
    return cut.form == ViaForm::leftM6 ? make_pair(a - flushNear() * KS, a + flushFar() * KS)
                                       : make_pair(a - flushFar() * KS, a + flushNear() * KS);
  return {a - pad, a + pad};
}
inline bool coversLanding(Seg s, int l, Via cut) {
  if (s.L != l || s.t != cross(l, cut))
    return false;
  if (l != FLUSH || cut.k != FLUSH || cut.form == ViaForm::standard)
    return contains(s, along(l, cut));
  auto [lo, hi] = metalSpan(l, cut);
  return s.a - LI[l].pad <= lo && s.b + LI[l].pad >= hi;
}

// Publishing and connectivity validation query the same tracks for many
// via landings. Small or unordered edits keep the original linear lookup.
inline bool searchByTrack(const vector<Seg> &runs) {
  return runs.size() >= 24 &&
         is_sorted(runs.begin(), runs.end(), [](Seg a, Seg b) { return pair{a.L, a.t} < pair{b.L, b.t}; });
}
template <class Match>
int findOnTrack(const vector<Seg> &runs, bool sorted, int layer, int track, Match match) {
  auto first = runs.begin();
  if (sorted) {
    first =
        lower_bound(first, runs.end(), pair{layer, track}, [](Seg s, auto k) { return pair{s.L, s.t} < k; });
    for (auto it = first; it != runs.end() && it->L == layer && it->t == track; ++it)
      if (match(*it))
        return int(it - runs.begin());
  } else {
    for (auto it = first; it != runs.end(); ++it)
      if (it->L == layer && it->t == track && match(*it))
        return int(it - runs.begin());
  }
  return -1;
}

// Visit board and private geometry in query order. Stop as soon as the
// predicate rejects an interval. A caller checking other owners can omit
// the current tree, including its standalone via metal, in one operation.
template <class Predicate>
bool allNearby(const View &view, int l, int track, int low, int high, Predicate accept,
               int ignoreOwner = INT_MAX) {
  if (!onTrack(l, track))
    return true;
  const auto &o = OCC[l];
  int ti = trackIdx(l, track), first = o.bi(low), last = o.bi(high);
  for (int b = first; b <= last; ++b)
    for (auto iv : o.bin(ti, b)) {
      if (iv.lo > high)
        break;
      if (iv.hi >= low && iv.net != ignoreOwner && (b == first || b == o.bi(iv.lo)) &&
          !view.shadowed(iv.net) && !accept(iv))
        return false;
    }
  auto checkTree = [&](int id, const Tree &t, bool canonical) {
    if (id == ignoreOwner)
      return true;
    auto first = t.runs.begin(), last = t.runs.end();
    if (canonical && t.runs.size() >= 16) {
      first = lower_bound(first, last, pair{l, track}, [](Seg s, auto key) {
        return pair{s.L, s.t} < key;
      });
      last = first;
      while (last != t.runs.end() && last->L == l && last->t == track)
        ++last;
    }
    for (auto it = first; it != last; ++it) {
      auto s = *it;
      if (s.L == l && s.t == track) {
        int lo = s.a - LI[l].pad, hi = s.b + LI[l].pad;
        if (hi >= low && lo <= high && !accept(Iv{lo, hi, id}))
          return false;
      }
    }
    // Jog pads on this track that no run of the tree covers.
    for (const Jog &j : t.jogs) {
      int lo = j.a - LI[l].pad, hi = j.a + LI[l].pad;
      if (j.L != l || track < j.t1 || track > j.t2 || hi < low || lo > high)
        continue;
      bool onTrack = false;
      jogTracks(j, [&](int tr) { onTrack |= tr == track; });
      if (!onTrack || any_of(t.runs.begin(), t.runs.end(), [&](const Seg &s) { return runAt(s, l, track, j.a); }))
        continue;
      if (!accept(Iv{lo, hi, id}))
        return false;
    }
    if (canonical)
      return true;
    for (auto c : t.cuts) {
      if ((c.k != l && c.k != l + 1) || cross(l, c) != track)
        continue;
      auto [lo, hi] = metalSpan(l, c);
      if (hi >= low && lo <= high &&
          none_of(t.runs.begin(), t.runs.end(), [&](Seg s) { return coversLanding(s, l, c); }) &&
          !accept(Iv{lo, hi, id}))
        return false;
    }
    return true;
  };
  for (const auto &[id, tree] : view.base)
    if (!view.candidate.count(id) && !checkTree(id, tree, false))
      return false;
  for (const auto &[id, tree] : view.candidate) {
    if (!view.candidateTracks || view.canonicalCandidates) {
      if (!checkTree(id, tree, view.canonicalCandidates))
        return false;
      continue;
    }
    if (id == ignoreOwner)
      continue;
    auto [first, last] = view.candidateTracks->at(id, l, track);
    for (auto it = first; it != last; ++it)
      if (it->hi >= low && it->lo <= high && !accept(*it))
        return false;
  }
  return true;
}
// Whether net id's metal [lo, hi] on (l, track) keeps id's NDR spacing (a
// hard rule) to the other nets' metal in view, outside its tapers.
bool ndrFits(int id, int l, int track, int lo, int hi, const View &view);
} // namespace brx
