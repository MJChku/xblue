// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/constructor.hpp"
#include "brx/polygon_fit.hpp"

namespace {
bool reserveAccess(int id, Term &term, Cand pin, int radius) {
  if (pin.via != 2 && CUT[0].check(pin.x, pin.y, id) < 0)
    return false;
  vector<int> tracks;
  int pitch = LI[1].tp;
  for (int v = trackCeil(1, pin.y - radius * pitch); onTrack(1, v) && v <= pin.y + radius * pitch;
       v = trackStep(1, v, 1))
    tracks.push_back(v);
  stable_sort(tracks.begin(), tracks.end(), [&](int a, int b) { return abs(a - pin.y) < abs(b - pin.y); });
  for (int tr : tracks) {
    if (CUT[1].check(pin.x, tr, id) < 0)
      continue;
    brx::Tree landing;
    landing.cuts = {{0, pin.x, pin.y}, {1, pin.x, tr}};
    landing.pins = {pin};
    landing.runs = {{0, pin.x, min(pin.y, tr), max(pin.y, tr)}, {1, tr, pin.x, pin.x}};
    static const brx::Patch empty;
    brx::Patch p{{id, move(landing)}};
    brx::View view{empty, p};
    auto &tree = p.at(id);
    // Explicitly fit both metal layers on the integer DEF grid. Check fixed
    // metal and pending reservations even when no wire has yet been committed.
    bool ok = true;
    for (auto &s : tree.runs) {
      if (!brx::fitPolygon(id, s, view) || !OCC[s.L].isFree(s.t, s.a - LI[s.L].pad, s.b + LI[s.L].pad, id)) {
        ok = false;
        break;
      }
    }
    if (!ok || !brx::windowErrors(id, tree, view).empty())
      continue;
    for (auto s : tree.runs) {
      int lo = s.a - LI[s.L].pad, hi = s.b + LI[s.L].pad;
      OCC[s.L].add(s.t, lo, hi, id);
      term.resv.push_back({s.L, s.t, lo, hi});
    }
    return true;
  }
  return false;
}
} // namespace
void assignAccess() {
  vector<pair<int, int>> order;
  for (int i = 0; i < int(NETS.size()); ++i)
    for (int u = 0; u < int(NETS[i].terms.size()); ++u)
      if (!NETS[i].terms[u].acc.empty())
        order.emplace_back(i, u);
  stable_sort(order.begin(), order.end(), [](auto a, auto b) {
    return NETS[a.first].terms[a.second].acc.size() < NETS[b.first].terms[b.second].acc.size();
  });
  r2on = true;
  for (auto [id, u] : order) {
    auto &term = NETS[id].terms[u];
    for (auto a : term.acc)
      if (onTrack(0, a.x) && brx::pinViewSafe(id, u, a))
        term.refineAccess.push_back(a);
    stable_sort(term.refineAccess.begin(), term.refineAccess.end(), [](Cand a, Cand b) {
      return bool(brx::boundarySide(a.x / KS, 9, 14)) < bool(brx::boundarySide(b.x / KS, 9, 14));
    });
    bool found = false;
    for (int radius : {2, 4, 8}) {
      for (auto a : term.refineAccess)
        if (reserveAccess(id, term, a, radius)) {
          term.acc.assign(1, a);
          OCC[0].add(a.x, a.y - LI[0].pad, a.y + LI[0].pad, id);
          found = true;
          break;
        }
      if (found)
        break;
    }
    if (!found)
      throw runtime_error("cannot reserve a legal M2 stub and M3 landing on " + NETS[id].name +
                          ", terminal " + to_string(u));
  }
  cerr << "[pa] reserved DRC-fitted escapes on both layers for " << order.size() << " terminals\n";
}
