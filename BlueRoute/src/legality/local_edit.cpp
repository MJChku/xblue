// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/polygon_fit.hpp"
#include "brx/physical.hpp"

namespace brx {
bool legalLocalEdit(int id, Patch &edit, bool respectReservations) {
  static const Patch empty;
  View before{empty, empty}, after{empty, edit};
  const auto &old = layouts[id];
  auto &candidate = edit.at(id);
  sort(candidate.cuts.begin(), candidate.cuts.end(), [](Via a, Via b) { return key(a) < key(b); });
  candidate.cuts.erase(
      unique(candidate.cuts.begin(), candidate.cuts.end(), [](Via a, Via b) { return key(a) == key(b); }),
      candidate.cuts.end());
  // An original VIA12 may connect through an M2 terminal polygon, without
  // an explicit run. Preserve those landings and fit every newly placed cut.
  for (auto v : candidate.cuts)
    if (none_of(old.cuts.begin(), old.cuts.end(), [&](Via p) { return key(v) == key(p); }))
      for (int l : {v.k - 1, v.k})
        if (l >= 0)
          candidate.runs.push_back({l, cross(l, v), along(l, v), along(l, v)});
  candidate.runs = mergeRuns(move(candidate.runs));
  // An edit that shortens or splits a run must not strand an existing cut:
  // its bare plate (above M2) fails minimum area and end-of-line keepout.
  auto covers = [](const vector<Seg> &runs, int l, int tr, int a) {
    return any_of(runs.begin(), runs.end(), [&](Seg s) {
      return s.L == l && s.t == tr && s.a - LI[l].pad <= a && a <= s.b + LI[l].pad;
    });
  };
  for (auto v : candidate.cuts)
    for (int l : {v.k - 1, v.k}) {
      if (l < 1 || l >= NL)
        continue;
      int tr = cross(l, v), a = along(l, v);
      if (!covers(candidate.runs, l, tr, a) && !covers(NETS[id].leads, l, tr, a) &&
          !covers(NETS[id].accessLandings, l, tr, a))
        return false;
    }
  if (!cleanCuts(id, candidate, after, true))
    return false;
  // Preserve established polygons outside the proposed edit. Validate every
  // new interval against the combined geometry, including changed neighbors.
  for (int pass = 0; pass < 8; ++pass) {
    bool changed = false;
    for (auto &s : candidate.runs) {
      auto it =
          lower_bound(old.runs.begin(), old.runs.end(), s, [](Seg a, Seg b) { return key(a) < key(b); });
      if (it != old.runs.end() && key(*it) == key(s))
        continue;
      auto original = s;
      if (!fitPolygon(id, s, after, respectReservations))
        return false;
      changed |= key(s) != key(original);
    }
    auto count = candidate.runs.size();
    candidate.runs = mergeRuns(move(candidate.runs));
    if (changed || count != candidate.runs.size())
      continue;
    for (auto rule : {physicalErrors, windowErrors}) {
      auto next = rule(id, candidate, after);
      if (next.empty())
        continue;
      auto existing = rule(id, old, before);
      if (!includes(existing.begin(), existing.end(), next.begin(), next.end()))
        return false;
    }
    Net net = NETS[id];
    net.segs = candidate.runs;
    net.vias = candidate.cuts;
    net.wjogs = candidate.jogs;
    for (int u = 0; u < int(net.terms.size()); ++u) {
      auto &term = net.terms[u];
      if (term.ioL >= 0 || term.chosen < 0)
        continue; // physical audit includes terminals reached through existing pin metal
      auto a = candidate.pins[u];
      if (none_of(term.refineAccess.begin(), term.refineAccess.end(), [&](Cand c) { return same(a, c); }))
        return false;
      term.acc.at(term.chosen) = a;
    }
    return supportsPrivateLandings(net, candidate.runs) && terminalsJoined(id, net);
  }
  return false;
}
} // namespace brx
