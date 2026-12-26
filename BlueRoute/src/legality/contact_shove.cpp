// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/window_rules.hpp"
#include "brx/physical.hpp"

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
    int clearance = max(LI[l].S, rule::minimumOverlap(l));
    for (int step : {0, -1, 1}) {
      int track = trackStep(l, s.t, step);
      if (!onTrack(l, track))
        continue;
      for (auto iv : nearby(board, l, track, lo - clearance, hi + clearance)) {
        if (iv.net < 0 || iv.net == id || !iv.physical)
          continue;
        if (step && !rule::facingEnds(lo - iv.hi, l) && !rule::facingEnds(iv.lo - hi, l) &&
            !rule::shortOverlap(l, lo, hi, iv.lo, iv.hi))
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
  int radius = 2 * rule::pitch[w.layer] * KS;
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
bool trim(Tree &, int); // src/refine/run_edit.cpp
namespace {
// moveContactToRun keeps an edit of each net it changes only when that net
// stays legal and gains no witness, floating conductor or short run beside
// fixed metal, and the target witness leaves both witness sets.
bool cleanContactEdit(int id, Witness w, Patch &p) {
  static const Patch empty;
  for (auto &[owner, t] : p)
    if (!legalLocalEdit(owner, p, false))
      return false;
  View after{empty, p}, before{empty, empty};
  for (auto &[owner, t] : p) {
    for (auto rule : {physicalErrors, windowErrors}) {
      auto next = rule(owner, t, after), prev = rule(owner, layouts[owner], before);
      if (!includes(prev.begin(), prev.end(), next.begin(), next.end()) || (owner == id && next.count(w)))
        return false;
    }
    if (floatingConductors(owner, treeNet(owner, t)) > floatingConductors(owner, treeNet(owner, layouts[owner])))
      return false;
    auto existing = shortRunsBesideFixed(owner, layouts[owner]);
    for (const auto &r : shortRunsBesideFixed(owner, t))
      if (!existing.count(r))
        return false;
  }
  publish(p);
  return true;
}
} // namespace
// The wire between two landings on a track can lie outside a worker that
// admits both vias through their other plates: the worker sees two pads of
// one net closer than the end spacing. Remove one of the two cuts and carry
// the run it joined on the adjacent layer along that run's own track to the
// nearest other run of the net on the witness layer (within eight tracks),
// where one cut of the same pair joins them. When one other net's run is in
// the way, try shifting that run alone by up to four tracks.
bool moveContactToRun(int id, Witness w) {
  static const Patch empty;
  View board{empty, empty};
  const auto &old = layouts[id];
  int l = w.layer, reach = 8 * rule::pitch[l] * KS;
  auto touches = [](Seg s, Via v) {
    return (v.k == s.L || v.k - 1 == s.L) && cross(s.L, v) == s.t && contains(s, along(s.L, v));
  };
  for (int k = 0; k < int(old.cuts.size()); ++k) {
    Via c = old.cuts[k];
    if ((c.k != l && c.k != l + 1) || cross(l, c) != w.track * KS ||
        abs(along(l, c) - w.along * KS) > 2 * rule::pitch[l] * KS)
      continue;
    int adj = c.k == l ? l - 1 : l + 1;
    if (adj < 0 || adj >= NL)
      continue;
    int ri = -1;
    for (int i = 0; i < int(old.runs.size()) && ri < 0; ++i)
      if (old.runs[i].L == adj && touches(old.runs[i], c))
        ri = i;
    if (ri < 0)
      continue;
    Seg r = old.runs[ri];
    // Targets in order of distance, then track: deterministic.
    vector<pair<int, int>> targets;
    for (const Seg &s : old.runs)
      if (s.L == l && s.t != cross(l, c) && abs(s.t - cross(l, c)) <= reach && contains(s, r.t))
        targets.emplace_back(abs(s.t - cross(l, c)), s.t);
    sort(targets.begin(), targets.end());
    targets.erase(unique(targets.begin(), targets.end()), targets.end());
    for (auto [distance, track] : targets) {
      Tree desired = old;
      desired.cuts.erase(desired.cuts.begin() + k);
      desired.cuts.push_back(crossing(c.k, l, track, r.t));
      desired.runs[ri].a = min(desired.runs[ri].a, track);
      desired.runs[ri].b = max(desired.runs[ri].b, track);
      if (!trim(desired, id))
        continue;
      {
        Patch p{{id, desired}};
        if (cleanContactEdit(id, w, p))
          return true;
      }
      auto blocked = obstacles(id, old, desired, board);
      set<pair<int, int>> attempted;
      for (auto [where, owner] : blocked) {
        auto &peer = layouts[owner];
        for (int j = 0; j < int(peer.runs.size()); ++j) {
          Seg q = peer.runs[j];
          if (q.L != where.L || q.t != where.t || q.a - LI[q.L].pad != where.a || q.b + LI[q.L].pad != where.b ||
              !attempted.emplace(owner, j).second)
            continue;
          for (int push : {-1, 1, -2, 2, -3, 3, -4, 4}) {
            Patch p{{id, desired}, {owner, peer}};
            if (translateTrunk(owner, p.at(owner), j, trackStep(q.L, q.t, push)) && cleanContactEdit(id, w, p))
              return true;
          }
          // A terminal stub in the way slides to another access of its pin.
          for (int u = 0; u < int(peer.pins.size()); ++u) {
            Cand a = peer.pins[u];
            if (a.via || NETS[owner].terms[u].ioL >= 0 || !touches(q, Via{0, a.x, a.y}))
              continue;
            for (auto b : NETS[owner].terms[u].refineAccess) {
              Patch p{{id, desired}, {owner, peer}};
              if (shiftAccess(p.at(owner), u, b) && cleanContactEdit(id, w, p))
                return true;
            }
          }
        }
      }
    }
  }
  return false;
}
} // namespace brx
