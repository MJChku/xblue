// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/window_rules.hpp"

namespace brx {
namespace {
struct BlockedRun {
  Seg run;
  int owner;
};
// Find the conductors actually in the path of the translated contact.
// A via constrained by a vertical trunk can be blocked one layer below
// the M4 corner, on a track outside the original witness neighborhood.
vector<BlockedRun> obstacles(int id, const Tree &old, const Tree &shifted, const View &board) {
  vector<BlockedRun> found;
  for (auto s : shifted.runs) {
    if (any_of(old.runs.begin(), old.runs.end(), [&](Seg r) { return key(r) == key(s); }))
      continue;
    int l = s.L, lo = s.a - LI[l].pad, hi = s.b + LI[l].pad;
    int clearance = max(LI[l].S, asap7::minimumOverlap(l));
    for (int step : {0, -1, 1}) {
      int track = trackStep(l, s.t, step);
      if (!onTrack(l, track))
        continue;
      for (auto iv : nearby(board, l, track, lo - clearance, hi + clearance)) {
        if (iv.net < 0 || iv.net == id || !iv.physical)
          continue;
        if (step && !asap7::facingEnds(lo - iv.hi, l) && !asap7::facingEnds(iv.lo - hi, l) &&
            !asap7::shortOverlap(l, lo, hi, iv.lo, iv.hi))
          continue;
        found.push_back({{l, track, iv.lo, iv.hi}, iv.net});
      }
    }
  }
  return found;
}
bool resolves(int id, int neighbor, Witness w, Patch &p) {
  static const Patch empty;
  // Both changed trees see the same replacement geometry throughout.
  if (!legalLocalEdit(id, p, false) || !legalLocalEdit(neighbor, p, false))
    return false;
  View after{empty, p}, before{empty, empty};
  for (auto &[owner, t] : p)
    for (auto rule : {physicalErrors, windowErrors}) {
      auto next = rule(owner, t, after), prev = rule(owner, layouts[owner], before);
      if (!includes(prev.begin(), prev.end(), next.begin(), next.end()) || (owner == id && next.count(w)))
        return false;
    }
  publish(p);
  return true;
}
} // namespace
bool shoveContact(int id, Witness w) {
  static const Patch empty;
  View board{empty, empty};
  Via pos = crossing(0, w.layer, w.track * KS, w.along * KS);
  const auto &old = layouts[id];
  int radius = 2 * asap7::pitchNm[w.layer] * KS;
  for (int i = 0; i < int(old.runs.size()); ++i) {
    Seg s = old.runs[i];
    if (abs(s.L - w.layer) > 1 || abs(s.t - cross(s.L, pos)) > radius || s.a - radius > along(s.L, pos) ||
        s.b + radius < along(s.L, pos))
      continue;
    for (int step : {-1, 1, -2, 2, -3, 3, -4, 4}) {
      Tree desired = old;
      if (!translateTrunk(id, desired, i, trackStep(s.L, s.t, step)))
        continue;
      auto blocked = obstacles(id, old, desired, board);
      set<pair<int, int>> attempted;
      for (auto [where, owner] : blocked) {
        auto &peer = layouts[owner];
        for (int j = 0; j < int(peer.runs.size()); ++j) {
          Seg r = peer.runs[j];
          if (r.L != where.L || r.t != where.t || r.a - LI[r.L].pad != where.a ||
              r.b + LI[r.L].pad != where.b || !attempted.emplace(owner, j).second)
            continue;
          for (int push : {-1, 1, -2, 2, -3, 3, -4, 4}) {
            Patch p{{id, desired}, {owner, peer}};
            if (translateTrunk(owner, p.at(owner), j, trackStep(r.L, r.t, push)) && resolves(id, owner, w, p))
              return true;
          }
        }
      }
    }
  }
  return false;
}
} // namespace brx
