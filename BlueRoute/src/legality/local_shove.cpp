// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/polygon_fit.hpp"
#include "brx/moves.hpp"

namespace brx {
bool translateTrunk(int id, Tree &t, int index, int newTrack) {
  auto old = t.runs[index];
  if (!onTrack(old.L, newTrack))
    return false;
  for (auto &term : NETS[id].terms)
    if (term.ioL == old.L && term.iot == old.t && contains(old, term.ioa))
      return false;
  set<int> incident;
  for (auto &via : t.cuts) {
    if ((via.k != old.L && via.k != old.L + 1) || cross(old.L, via) != old.t ||
        !contains(old, along(old.L, via)))
      continue;
    if (!via.k)
      return false;
    int adj = via.k == old.L ? old.L - 1 : old.L + 1;
    auto q = find_if(t.runs.begin(), t.runs.end(), [&](Seg s) {
      return s.L == adj && s.t == cross(adj, via) && contains(s, along(adj, via));
    });
    if (q == t.runs.end())
      return false;
    q->a = min(q->a, newTrack);
    q->b = max(q->b, newTrack);
    via = crossing(via.k, old.L, newTrack, along(old.L, via));
    incident.insert(int(q - t.runs.begin()));
  }
  t.runs[index].t = newTrack;
  // Rebuild only the touched perpendiculars. Leaving the former endcap
  // behind would keep the original gap blocked after moving its via.
  incident.insert(index);
  for (int j : incident)
    if (!trimContacts(id, t, j))
      return false;
  return true;
}
bool shoveForClearance(int id, Witness w, bool respectReservations) {
  static const Patch empty;
  View board{empty, empty};
  int l = w.layer, tr = w.track * KS, a = w.along * KS,
      radius = (rule::minLength[l] + rule::gap[l]) * KS;
  set<int> owners;
  for (int lane : {-1, 0, 1}) {
    int t = trackStep(l, tr, lane);
    for (auto iv : nearby(board, l, t, a - radius, a + radius)) {
      int owner = isHalo(iv.net) ? iv.net - INT_MIN : iv.net;
      if (owner >= 0 && owner != id && !hardNdr(owner)) // an NDR net's halos hold its rule where it is
        owners.insert(owner);
    }
  }
  Via site = crossing(0, l, tr, a);
  for (int owner : owners) {
    auto &tree = layouts[owner];
    for (int i = 0; i < int(tree.runs.size()); ++i) {
      Seg s = tree.runs[i];
      if (abs(s.L - l) > 1 || abs(s.t - cross(s.L, site)) > radius || along(s.L, site) < s.a - radius ||
          along(s.L, site) > s.b + radius)
        continue;
      for (int d : {-1, 1, -2, 2, -3, 3, -4, 4}) {
        Patch p{{id, layouts[id]}, {owner, tree}};
        if (!translateTrunk(owner, p.at(owner), i, trackStep(s.L, s.t, d)))
          continue;
        View view{empty, p};
        if (!legalLocalEdit(owner, p, respectReservations))
          continue;
        for (auto &focus : p.at(id).runs) {
          if (focus.L == l && abs(focus.t - tr) <= LI[l].tp && focus.a - radius <= a && focus.b + radius >= a)
            fitPolygon(id, focus, view, respectReservations);
        }
        if (!legalLocalEdit(id, p, respectReservations) || !legalLocalEdit(owner, p, respectReservations))
          continue;
        if (physicalErrors(id, p.at(id), view).count(w) || windowErrors(id, p.at(id), view).count(w))
          continue;
        publish(p);
        return true;
      }
    }
  }
  return false;
}
} // namespace brx
