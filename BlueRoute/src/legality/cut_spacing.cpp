// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/polygon_fit.hpp"

namespace brx {
// cutConflict with the plain spacing of v's layer when no landing is wide.
struct CutCheck {
  Via v;
  rule::CutSpacing plain;
  bool operator()(Via b) const {
    return b.k == v.k && (rule::anyWideLanding ? rule::cutConflict(v.k, v.x - b.x, v.y - b.y) : plain.conflict(v.x - b.x, v.y - b.y));
  }
};
bool cleanCuts(int id, const Tree &t, const View &view, bool sorted) {
  size_t first = 0;
  for (size_t vi = 0; vi < t.cuts.size(); ++vi) {
    auto v = t.cuts[vi];
    if (v.k > routingTopOf(id))
      return false;
    if (v.x < 0 || v.y < 0 || v.x > DIEX || v.y > DIEY || v.x % KS || v.y % KS)
      return false;
    for (int l : {v.k - 1, v.k})
      if (l >= 0 && !onTrack(l, cross(l, v)))
        return false;
    if (!v.k) {
      auto match = [&](Cand a) { return !a.via && a.x == v.x && a.y == v.y; };
      if (none_of(t.pins.begin(), t.pins.end(), match) &&
          none_of(NETS[id].additionalAccess.begin(), NETS[id].additionalAccess.end(),
                  [&](auto p) { return match(p.second); }))
        return false;
    }
    const auto &grid = CUT[v.k];
    if (grid.excluded(v.x, v.y))
      return false;
    const CutCheck conflicts{v, grid.spacing};
    int state = grid.crossingState(v.x, v.y);
    // A pin cut counting its neighbours was checked against every cut when
    // it was reserved, and so was every later one.
    if (rule::countsAdjacentCuts(v.k)) {
      bool reserved = false;
      for (auto b : grid.cells[size_t(v.x >> grid.sh) * grid.ny + (v.y >> grid.sh)])
        reserved |= b.x == v.x && b.y == v.y && b.net == id;
      if (reserved)
        continue;
    }
    if (state) {
      // An exact-only crossing can collide only with owners in its own
      // bucket. A private edit may shadow some or all of those owners.
      int radius = state == 128 ? 0 : grid.D;
      for (int x = max(0, (v.x - radius) >> grid.sh); x <= min(grid.nx - 1, (v.x + radius) >> grid.sh); ++x)
        for (int y = max(0, (v.y - radius) >> grid.sh); y <= min(grid.ny - 1, (v.y + radius) >> grid.sh); ++y)
          for (auto b : grid.cells[size_t(x) * grid.ny + y])
            if (conflicts({v.k, b.x, b.y}) && !view.shadowed(b.net))
              return false;
    }
    if (sorted)
      while (first < vi && (t.cuts[first].k < v.k || t.cuts[first].x <= v.x - grid.D))
        ++first;
    for (size_t j = first; j < vi; ++j)
      if (conflicts(t.cuts[j]))
        return false;
    if (rule::anyWideLanding) {
      // A fixed lead cut of the net is selected alone by DRT: no notch to it.
      for (auto c : NETS[id].leadCuts)
        if (rule::landingNotch(v.k, c.k, c.x - v.x, c.y - v.y))
          return false;
      for (size_t j = 0; j < vi; ++j)
        if (rule::landingConflict(v.k, t.cuts[j].k, t.cuts[j].x - v.x, t.cuts[j].y - v.y))
          return false;
    }
    // Landings of the cut layers below and above on the shared layers (a
    // wide one makes its layer's landing wide).
    for (const auto &sh2 : grid.shared) {
      if (!rule::anyWideLanding)
        break;
      if (!sh2.wide)
        continue;
      const auto &g = CUT[sh2.other];
      for (int x = max(0, (v.x - sh2.reach) >> g.sh); x <= min(g.nx - 1, (v.x + sh2.reach) >> g.sh); ++x)
        for (int y = max(0, (v.y - sh2.reach) >> g.sh); y <= min(g.ny - 1, (v.y + sh2.reach) >> g.sh); ++y)
          for (auto b : g.cells[size_t(x) * g.ny + y])
            if (!view.shadowed(b.net) && rule::landingConflict(v.k, sh2.other, b.x - v.x, b.y - v.y))
              return false;
    }
    bool clean = true;
    view.local([&](int other, const Tree &q) {
      if (other != id)
        for (auto b : q.cuts)
          if (conflicts(b) || (rule::anyWideLanding && rule::landingConflict(v.k, b.k, b.x - v.x, b.y - v.y)))
            clean = false;
    });
    if (!clean)
      return false;
    // A landing that reaches the next tracks keeps their wires spaced.
    bool free = true;
    wideLandingTracks(v.k, v.x, v.y, [&](int l, int tr, int lo, int hi) {
      vector<Iv> near;
      OCC[l].conflicts(tr, lo, hi, id, near);
      for (const auto &c : near)
        free &= c.net >= 0 && view.shadowed(c.net);
      auto apart = [&](Seg r) {
        return !(r.L == l && r.t == tr && r.a - LI[l].pad < hi + LI[l].S && r.b + LI[l].pad > lo - LI[l].S);
      };
      view.local([&](int other, const Tree &q) {
        if (other != id)
          for (auto r : q.runs)
            free &= apart(r);
      });
      // Its own wires beside it cannot touch it: same-net spacing.
      if (tr != (rule::tracksAlongX[l] ? v.x : v.y))
        for (auto r : t.runs)
          free &= apart(r);
      return free;
    });
    if (!free)
      return false;
  }
  // Wires of the tree beside the reaching landings of other edits.
  if (!rule::anyLandingReaches)
    return true;
  bool free = true;
  view.local([&](int other, const Tree &q) {
    if (other != id)
      for (auto b : q.cuts)
        wideLandingTracks(b.k, b.x, b.y, [&](int l, int tr, int lo, int hi) {
          for (auto r : t.runs)
            free &= !(r.L == l && r.t == tr && r.a - LI[l].pad < hi + LI[l].S && r.b + LI[l].pad > lo - LI[l].S);
          return free;
        });
  });
  return free;
}

} // namespace brx
