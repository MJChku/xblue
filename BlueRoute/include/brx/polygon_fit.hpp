// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/window_rules.hpp"
namespace brx {
// The tree's wrong-way jog pads on the tracks they cross keep the jog's
// spacing to other nets' metal and reservations there.
bool jogPadsClear(int id, const Tree &, const View &);
bool fitPolygon(int id, Seg &, const View &, bool respectReservations = true,
                pair<int, int> *inspected = nullptr, const pair<int, int> *limit = nullptr);
// Metal length (KS) the polygon [lo, hi] on track t needs for the minimum
// area: cut landings among `cuts` wider than the wire supply part of it.
int wideRequiredLength(int L, int t, int lo, int hi, const vector<Via> &cuts);
inline int requiredLength(int L, int t, int lo, int hi, const vector<Via> &cuts) {
  if (!rule::wideLanding[L])
    return max(rule::minSize[L], rule::minLength[L]) * KS;
  return wideRequiredLength(L, t, lo, hi, cuts);
}
bool cleanCuts(int id, const Tree &, const View &, bool sorted = false);
// A join under evaluation may raise its net's routing top for the checks of
// that join only, on this thread (so that joins of one net can be evaluated
// side by side): the routing top cleanCuts holds net id's cuts to.
inline thread_local int trialTopNet = -1, trialTop = 0;
inline int routingTopOf(int id) {
  return id == trialTopNet ? max(NETS[id].routingTop, trialTop) : NETS[id].routingTop;
}
} // namespace brx
