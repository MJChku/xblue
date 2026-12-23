// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/refinement.hpp"

namespace brx {
inline pair<int, int> metalSpan(int l, Via cut) {
  int a = along(l, cut), pad = LI[l].pad;
  if (l == 4 && cut.k == 4 && cut.form != ViaForm::standard)
    return cut.form == ViaForm::leftM6 ? make_pair(a - 12 * KS, a + 34 * KS)
                                       : make_pair(a - 34 * KS, a + 12 * KS);
  return {a - pad, a + pad};
}
inline bool coversLanding(Seg s, int l, Via cut) {
  if (s.L != l || s.t != cross(l, cut))
    return false;
  if (l != 4 || cut.k != 4 || cut.form == ViaForm::standard)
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
  for (const auto &[id, tree] : view.candidate)
    if (!checkTree(id, tree, view.canonicalCandidates))
      return false;
  return true;
}
} // namespace brx
