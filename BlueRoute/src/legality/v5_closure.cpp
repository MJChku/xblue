// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/construction_policy.hpp"
#include "brx/interval_bridge.hpp"
#include "brx/physical.hpp"
#include "brx/polygon_fit.hpp"
#include "brx/window_rules.hpp"
#include "brx/nearby.hpp"

namespace brx {
namespace {
const int &m6 = FLUSH; // routing layer above the flush cut
// A flush V5 sits up to a pad beyond its M6 run's end (fitEnd), and stays
// there when a repair resets its form: a V5 touches an M6 run where it
// lies on the run's metal.
bool touches(Seg s, Via c) {
  int a = along(s.L, c);
  return (c.k == s.L || c.k == s.L + 1) && cross(s.L, c) == s.t &&
         (contains(s, a) || (s.L == m6 && c.k == m6 && s.a - LI[s.L].pad <= a && a <= s.b + LI[s.L].pad));
}
} // namespace
// The tree's chosen accesses, as fitV5Ends sees them (finalNet).
Net treeNet(int id, const Tree &t) {
  Net net = NETS[id];
  net.segs = t.runs;
  net.vias = t.cuts;
  for (int u = 0; u < int(net.terms.size()); ++u)
    if (net.terms[u].chosen >= 0 && net.terms[u].ioL < 0)
      net.terms[u].acc[net.terms[u].chosen] = t.pins[u];
  return net;
}
namespace {
size_t components(int id, const Tree &t) {
  auto groups = terminalGroups(id, treeNet(id, t));
  return set<int>(groups.begin(), groups.end()).size();
}
// Does cut c, seen from its run on layer `from`, land on terminal metal (a
// pin, macro lead or fixed landing) rather than on a run of the tree?
bool landsOnTerminal(int id, const Tree &t, Via c, int from) {
  int l = c.k == from ? from - 1 : from + 1;
  if (l < 0)
    return true;
  int tr = cross(l, c), a = along(l, c);
  auto covers = [&](const vector<Seg> &runs) {
    return any_of(runs.begin(), runs.end(), [&](Seg s) {
      return s.L == l && s.t == tr && s.a - LI[l].pad <= a && a <= s.b + LI[l].pad;
    });
  };
  if (covers(t.runs))
    return false;
  int x = c.y / KS, y = c.x / KS;
  return covers(NETS[id].leads) || covers(NETS[id].accessLandings) ||
         any_of(pinGeometry[id].begin(), pinGeometry[id].end(), [&](const PinShape &p) {
           return p.rect.layer == l + 1 && p.rect.x1 <= x && x <= p.rect.x2 && p.rect.y1 <= y && y <= p.rect.y2;
         });
}
// Remove dead ends from M3 up: a run with at most one contact, together
// with that contact, when no terminal loses its component.
void pruneDeadEnds(int id, Tree &t, int limit = INT_MAX) {
  const size_t parts = components(id, t);
  for (bool changed = true; changed && limit-- > 0;) {
    changed = false;
    for (int i = 0; i < int(t.runs.size()) && !changed; ++i) {
      Seg s = t.runs[i];
      if (s.L < 1)
        continue;
      vector<int> contacts;
      for (int k = 0; k < int(t.cuts.size()); ++k)
        if (touches(s, t.cuts[k]))
          contacts.push_back(k);
      if (contacts.size() > 1 || (contacts.size() == 1 && landsOnTerminal(id, t, t.cuts[contacts[0]], s.L)))
        continue;
      Tree trial = t;
      trial.runs.erase(trial.runs.begin() + i);
      if (!contacts.empty())
        trial.cuts.erase(trial.cuts.begin() + contacts[0]);
      if (components(id, trial) != parts)
        continue;
      t = move(trial);
      changed = true;
    }
  }
}
using AcceptTree = function<bool(const Tree &, const View &)>;
// A join found but not published (bridgeNear evaluated side by side with
// others): the patch, and the routing top the net takes with it.
struct Found {
  Patch patch;
  int top = 0;
};
// Trial `index` of a list evaluated side by side, where only the first
// trial (in list order) that joins counts: once an earlier trial has
// joined, this one is dropped.
struct Speculation {
  const atomic<int> &first;
  int index;
  bool dropped() const { return index > first.load(memory_order_relaxed); }
};
// Join the two terminal components of `trimmed` near `center`, or accept
// it unchanged when it is still one component.
// `barred` is a cut the caller removed (k < 0: none): the search does not
// put it back. It is barred in the traversal itself, since the first
// arrival on a free interval stands for the whole interval. `gaps` are M6
// spans the caller opened: no run of the traversal closes one again.
// `merged`: the join is checked against the M6 polygons the writer emits
// (runs on a track within its same-track spacing merge), so a traversal
// run may enter an opened span as long as no polygon takes two V5s.
// With `found`, a join is stored there instead of published; with `spec`,
// the search stops passing anything once the trial is dropped.
bool bridgeNear(int id, Via center, int radius, int top, const Tree &trimmed, Via barred, const vector<Seg> &gaps,
                int budget, const AcceptTree &accept, bool merged = false, Found *found = nullptr,
                const Speculation *spec = nullptr) {
  static const Patch empty;
  Net net = treeNet(id, trimmed);
  auto groups = terminalGroups(id, net);
  set<int> roots(groups.begin(), groups.end());
  if (roots.size() == 1) {
    Patch patch{{id, trimmed}};
    View after{empty, patch};
    if (!legalLocalEdit(id, patch, false) || !accept(patch.at(id), after))
      return false;
    if (found)
      *found = {move(patch), NETS[id].routingTop};
    else
      publish(patch);
    return true;
  }
  if (roots.size() != 2)
    return false;
  // A run of the traversal that ends on the barred cut's position crosses
  // there; no site sits on it either.
  auto reopens = [&](Seg s) {
    if (barred.k < 0 || (s.L != barred.k && s.L != barred.k - 1) || s.t != cross(s.L, barred))
      return false;
    int a = along(s.L, barred);
    return s.a == a || s.b == a;
  };
  vector<Anchor> sites[2], beyond[2];
  // The traversal cannot start on fixed terminal metal (it is not the
  // net's own on the board): a site there starts on the layers above and
  // below, through a cut onto it, and the join adds that cut and a stub.
  map<tuple<int, int, int>, pair<Via, Seg>> lifted;
  map<tuple<int, int, int>, Seg> extended;
  auto addSites = [&](Seg s, int group) {
    if (!roots.count(group) || abs(s.t - cross(s.L, center)) > radius)
      return;
    int axis = along(s.L, center);
    int a = max(s.a, axis - radius), b = min(s.b, axis + radius);
    if (a > b)
      return;
    auto &side = sites[group != *roots.begin()];
    for (int at : {clamp(axis, a, b), a, b})
      if (!reopens({s.L, s.t, at, at}))
        side.push_back({-1, s.L, s.t, at, {0, 0, -1}});
    if (OCC[s.L].isFree(s.t, clamp(axis, a, b) - LI[s.L].pad, clamp(axis, a, b) + LI[s.L].pad, id))
      return;
    for (int l : {s.L - 1, s.L + 1}) {
      if (l < 0 || l > top)
        continue;
      for (int t = trackCeil(l, a); onTrack(l, t) && t <= b; t = trackStep(l, t, 1)) {
        int x = LI[s.L].vert ? s.t : t, y = LI[s.L].vert ? t : s.t;
        Via cut{max(l, s.L), x, y};
        Seg on{l, t, s.t, s.t};
        if (reopens(on) || CUT[cut.k].check(x, y, id) < 0 || lifted.count({l, t, s.t}))
          continue;
        // The join's legality check fits the cut's plate on the terminal
        // metal's layer (legalLocalEdit): a site whose plate cannot fit
        // there (a macro's blockage beside its pin) only spends the budget.
        Seg plate{s.L, s.t, t, t};
        if (!fitPolygon(id, plate, View{empty, empty}, false))
          continue;
        lifted[{l, t, s.t}] = {cut, Seg{s.L, s.t, t, t}};
        side.push_back({-1, l, t, s.t, {0, 0, -1}});
      }
    }
    // Nor along the terminal metal's own track, the one way off an IO pin
    // whose cuts above and below are taken (at the die edge): a site just
    // clear of each end of it starts there, and the join adds the run back
    // onto it. These sites join a second traversal, after the first fails.
    const int pad = LI[s.L].pad, gap = pad + OCC[s.L].S, die = LI[s.L].vert ? DIEY : DIEX;
    allNearby(View{empty, empty}, s.L, s.t, a, b, [&](Iv v) {
      if (v.net != fixedOwner(id) || !v.physical)
        return true;
      for (int end : {v.lo, v.hi}) {
        int out = end == v.lo ? end - gap : end + gap;
        if (out - pad < 0 || out + pad > die || abs(out - axis) > radius || extended.count({s.L, s.t, out}) ||
            !OCC[s.L].isFree(s.t, out - pad, out + pad, id))
          continue;
        extended[{s.L, s.t, out}] = Seg{s.L, s.t, min(out, end), max(out, end)};
        beyond[&side == &sites[1]].push_back({-1, s.L, s.t, out, {0, 0, -1}});
      }
      return true;
    });
  };
  for (auto [s, group] : componentRuns(id, net))
    addSites(s, group);
  // Fixed macro leads and pin shapes join where routed metal does.
  Net withLeads = net;
  withLeads.segs.insert(withLeads.segs.end(), NETS[id].leads.begin(), NETS[id].leads.end());
  for (auto [s, group] : componentRuns(id, withLeads))
    if (find_if(net.segs.begin(), net.segs.end(), [&](Seg o) { return key(o) == key(s); }) == net.segs.end())
      addSites(s, group);
  for (const auto &p : pinGeometry[id]) {
    int l = p.rect.layer - 1;
    if (l < 0 || l > top || p.terminal >= int(groups.size()))
      continue;
    Via lo{0, p.rect.y1 * KS, p.rect.x1 * KS}, hi{0, p.rect.y2 * KS, p.rect.x2 * KS};
    for (int t = trackCeil(l, cross(l, lo)); onTrack(l, t) && t <= cross(l, hi); t = trackStep(l, t, 1))
      addSites({l, t, along(l, lo), along(l, hi)}, groups[p.terminal]);
  }
  if ((sites[0].empty() && beyond[0].empty()) || (sites[1].empty() && beyond[1].empty()))
    return false;
  Patch base{{id, trimmed}};
  const TreeTracks tracks(base);
  View board{empty, base};
  board.candidateTracks = &tracks;
  int tries = 0;
  bool exhausted = false;
  // Once the join budget is spent no join is accepted: the rest of the
  // traversal passes nothing.
  // In the second traversal, a run that lies on a run of the tree adds no
  // metal and is not fitted again (the M5 under a V5 on the last M6 track
  // already reaches past the die edge, and no fit of it passes).
  bool second = false;
  auto passable = [&](Seg s) {
    return !exhausted && !(spec && spec->dropped()) && abs(s.t - cross(s.L, center)) <= radius && s.a >= along(s.L, center) - radius &&
           s.b <= along(s.L, center) + radius && !reopens(s) &&
           (merged || none_of(gaps.begin(), gaps.end(),
                              [&](Seg g) { return g.L == s.L && g.t == s.t && s.a < g.b && s.b > g.a; })) &&
           ((second && any_of(trimmed.runs.begin(), trimmed.runs.end(),
                              [&](Seg r) { return r.L == s.L && r.t == s.t && r.a <= s.a && s.b <= r.b; })) ||
            fitPolygon(id, s, board, false));
  };
  auto join = [&](JoiningPath &path) {
    if (exhausted || (spec && spec->dropped()) || !all_of(path.runs.begin(), path.runs.end(), passable))
      return false;
    for (auto c : path.cuts)
      if (barred.k >= 0 && key(c) == key(barred))
        return false;
    // An M6 polygon that takes two V5s cannot land both flush: skip a join
    // that puts a V5 on one with another V5, its own or the tree's, before
    // the full evaluation.
    for (auto c : path.cuts) {
      if (c.k != m6)
        continue;
      vector<pair<int, int>> spans;
      for (const auto *runs : {&trimmed.runs, &as_const(path.runs)})
        for (auto r : *runs)
          if (r.L == m6 && r.t == c.x)
            spans.push_back({r.a - LI[m6].pad, r.b + LI[m6].pad});
      sort(spans.begin(), spans.end());
      int lo = c.y, hi = c.y, reach = merged ? LI[m6].S : 0;
      for (bool grew = true; grew;) {
        grew = false;
        for (auto [a, b] : spans)
          if (a <= hi + reach && b >= lo - reach && (a < lo || b > hi))
            lo = min(lo, a), hi = max(hi, b), grew = true;
      }
      set<int> v5s;
      for (const auto *cuts : {&trimmed.cuts, &as_const(path.cuts), &as_const(NETS[id].leadCuts)})
        for (auto o : *cuts)
          if (o.k == m6 && o.x == c.x && o.y >= lo && o.y <= hi)
            v5s.insert(o.y);
      if (v5s.size() > 1)
        return false;
    }
    if (merged)
      for (auto r : path.runs) {
        if (r.L != m6)
          continue;
        vector<pair<int, int>> spans;
        for (const auto *runs : {&trimmed.runs, &as_const(path.runs)})
          for (auto o : *runs)
            if (o.L == m6 && o.t == r.t)
              spans.push_back({o.a - LI[m6].pad, o.b + LI[m6].pad});
        int lo = r.a - LI[m6].pad, hi = r.b + LI[m6].pad;
        for (bool grew = true; grew;) {
          grew = false;
          for (auto [a, b] : spans)
            if (a <= hi + LI[m6].S && b >= lo - LI[m6].S && (a < lo || b > hi))
              lo = min(lo, a), hi = max(hi, b), grew = true;
        }
        set<int> v5s;
        for (const auto *cuts : {&trimmed.cuts, &as_const(path.cuts), &as_const(NETS[id].leadCuts)})
          for (auto o : *cuts)
            if (o.k == m6 && o.x == r.t && o.y >= lo && o.y <= hi)
              v5s.insert(o.y);
        if (v5s.size() > 1)
          return false;
      }
    // The first joins the search meets are the shortest; keep the
    // evaluation bounded where none of them lands flush.
    if (++tries > budget) {
      exhausted = true;
      return false;
    }
    for (const auto &end : {path.from, path.to}) {
      auto up = lifted.find({end.layer, end.track, end.along});
      if (up != lifted.end()) {
        path.cuts.push_back(up->second.first);
        path.runs.push_back(up->second.second);
      }
      auto stub = second ? extended.find({end.layer, end.track, end.along}) : extended.end();
      if (stub != extended.end())
        path.runs.push_back(stub->second);
    }
    Patch patch = base;
    auto &t = patch.at(id);
    t.runs.insert(t.runs.end(), path.runs.begin(), path.runs.end());
    t.cuts.insert(t.cuts.end(), path.cuts.begin(), path.cuts.end());
    // The join's cuts raise the net's routing top for its checks, and for
    // good once it is taken.
    int raised = NETS[id].routingTop;
    for (auto v : path.cuts)
      raised = max(raised, v.k);
    View after{empty, patch};
    trialTopNet = id, trialTop = raised;
    const bool joined = legalLocalEdit(id, patch, false) && accept(t, after);
    trialTopNet = -1;
    if (!joined)
      return false;
    if (found) {
      *found = {move(patch), raised};
      return true;
    }
    NETS[id].routingTop = raised;
    publish(patch);
    return true;
  };
  // A wide search (budget above 64 joins) also gets a larger traversal quota.
  JoiningPath path;
  const array<int, 4> box{center.x - radius, center.y - radius, center.x + radius, center.y + radius};
  const size_t quota = budget > 64 ? size_t(1) << 22 : size_t(1) << 18;
  if (!sites[0].empty() && !sites[1].empty() &&
      intervalBridge(id, top, sites[0], sites[1], path, join, quota, passable, &box))
    return true;
  if (beyond[0].empty() && beyond[1].empty())
    return false;
  for (int side : {0, 1})
    sites[side].insert(sites[side].end(), beyond[side].begin(), beyond[side].end());
  second = true;
  tries = 0;
  exhausted = false;
  return intervalBridge(id, top, sites[0], sites[1], path, join, quota, passable, &box);
}
// One rejoin of openLanding: bridgeNear's arguments.
struct Rejoin {
  shared_ptr<const Tree> tree;
  Via center;
  int radius, top;
  Via barred;
  shared_ptr<const vector<Seg>> gaps;
};
// Take the first of the rejoins, in list order, that joins. They do not
// change the board until one is taken, so they are evaluated side by side,
// and each one after a rejoin that joined is dropped. The result is the
// one the list in order would give.
bool firstRejoin(int id, const vector<Rejoin> &rejoins, int budget, const AcceptTree &accept, bool merged) {
  const int n = rejoins.size();
  atomic<int> first{INT_MAX};
  vector<Found> found(n);
  vector<exception_ptr> failed(n);
#pragma omp parallel for schedule(dynamic, 1)
  for (int i = 0; i < n; ++i) {
    const Speculation spec{first, i};
    if (spec.dropped())
      continue;
    const auto &r = rejoins[i];
    try {
      if (!bridgeNear(id, r.center, r.radius, r.top, *r.tree, r.barred, *r.gaps, budget, accept, merged, &found[i],
                      &spec))
        continue;
    } catch (...) {
      failed[i] = current_exception();
      continue;
    }
    for (int f = first.load(); i < f && !first.compare_exchange_weak(f, i);) {
    }
  }
  const int taken = first.load();
  for (int i = 0; i < min(n, taken); ++i)
    if (failed[i])
      rethrow_exception(failed[i]);
  if (taken == INT_MAX)
    return false;
  NETS[id].routingTop = found[taken].top;
  publish(found[taken].patch);
  return true;
}
// A V5 can land flush only on an end of its M6 polygon, and only one end of
// a polygon may carry a flush V5. Open the M6 wire next to the blocked cut
// (on one side or both), drop what dangles, and rejoin the two parts
// locally, first below M6.
bool openLanding(int id, Via v, bool wide, const AcceptTree &accept, bool merged = false) {
  const auto &tree = layouts[id];
  vector<Rejoin> rejoins;
  for (int i = 0; i < int(tree.runs.size()); ++i) {
    Seg s = tree.runs[i];
    if (s.L != m6 || s.t != v.x || v.y < s.a - LI[m6].pad || v.y > s.b + LI[m6].pad)
      continue;
    vector<int> at;
    for (auto c : tree.cuts)
      if ((c.k == m6 || c.k == m6 + 1) && c.x == s.t && c.y >= s.a - LI[m6].pad && c.y <= s.b + LI[m6].pad)
        at.push_back(c.y);
    sort(at.begin(), at.end());
    at.erase(unique(at.begin(), at.end()), at.end());
    int j = lower_bound(at.begin(), at.end(), v.y) - at.begin();
    if (j == int(at.size()) || at[j] != v.y)
      break;
    // Links to open: left of the cut, right of it, both; or a cut itself:
    // the blocked one, or a V6 beside it whose pad covers its flush end
    // (a V5 stacked under a V6 can never land flush).
    for (int mode = 0; mode < 6; ++mode) {
      bool left = mode == 0 || mode == 2, right = mode == 1 || mode == 2;
      if ((left && j == 0) || (right && j + 1 == int(at.size())))
        continue;
      Tree t = tree;
      Via barred{-1, 0, 0};
      vector<Seg> gaps;
      int lo = left ? at[j - 1] : s.a, hi = right ? at[j + 1] : s.b;
      if (mode >= 3) {
        int k = mode == 3 ? j : mode == 4 ? j - 1 : j + 1;
        if (k < 0 || k >= int(at.size()) ||
            (mode > 3 && abs(at[k] - v.y) > (rule::lowerPad[m6 + 1] + flushNear()) * KS))
          continue;
        auto cut = find_if(t.cuts.begin(), t.cuts.end(), [&](Via c) {
          return (mode == 3 ? key(c) == key(v) : c.k == m6 + 1) && c.x == s.t && c.y == at[k];
        });
        if (cut == t.cuts.end())
          continue;
        barred = *cut;
        t.cuts.erase(cut);
        lo = hi = at[k];
      } else {
        t.runs.erase(t.runs.begin() + i);
        if (left)
          gaps.push_back({m6, s.t, at[j - 1], v.y});
        if (right)
          gaps.push_back({m6, s.t, v.y, at[j + 1]});
        // A flush landing moved its wire end past the cut (fitEnd).
        if (left)
          t.runs.push_back({m6, s.t, min(s.a, at[j - 1]), at[j - 1]});
        t.runs.push_back({m6, s.t, left ? v.y : min(s.a, v.y), right ? v.y : max(s.b, v.y)});
        if (right)
          t.runs.push_back({m6, s.t, at[j + 1], max(s.b, at[j + 1])});
      }
      for (auto &c : t.cuts)
        if (c.k == m6 && c.x == s.t)
          c.form = ViaForm::standard;
      Via center{m6, s.t, (lo + hi) / 2};
      int radius = max(8 * rule::pitch[m6] * KS, (hi - lo) / 2 + 4 * rule::pitch[m6] * KS);
      // Rejoin with the opened pieces in place (a lone V5 on a stub lands
      // flush), then without the pieces and what hangs right off them, then
      // without every dead end they leave.
      auto opened = make_shared<Tree>(move(t));
      auto pruned = make_shared<Tree>(*opened), trimmed = make_shared<Tree>(*opened);
      pruneDeadEnds(id, *pruned);
      pruneDeadEnds(id, *trimmed, 2);
      auto spans = make_shared<const vector<Seg>>(move(gaps));
      for (int scale : wide ? vector<int>{4, 8} : vector<int>{1, 2})
        for (const auto &trial : {opened, trimmed, pruned})
          for (int top : {3, MAXL})
            if (trial == opened || (trial == trimmed ? trimmed->runs.size() != opened->runs.size()
                                                     : pruned->runs.size() != trimmed->runs.size()))
              rejoins.push_back({trial, center, scale * radius, top, barred, spans});
    }
  }
  return firstRejoin(id, rejoins, wide ? 256 : 64, accept, merged);
}
} // namespace
// Fixed metal (another net's pin lead) on a track next to one of the
// tree's runs that runs in parallel with it for less than the layer's
// minimum run (ASAP7 M4.S.5/M5.S.5). Routed wires keep this rule in
// fitPolygon; a fixed lead's tip is not checked there.
set<array<int, 5>> shortRunsBesideFixed(int id, const Tree &t) {
  set<array<int, 5>> out;
  static const Patch empty;
  const View view{empty, empty};
  for (const auto &s : t.runs) {
    const int overlap = rule::minimumOverlap(s.L);
    if (!overlap)
      continue;
    // The emitted extent, as the writer draws it: the line-end extension,
    // or a cut's pad where one of the tree's cuts lands on the run.
    int lo = s.a - LI[s.L].ext, hi = s.b + LI[s.L].ext;
    for (const auto &v : t.cuts) {
      int cross = LI[s.L].vert ? v.x : v.y, along = LI[s.L].vert ? v.y : v.x;
      if ((v.k == s.L || v.k - 1 == s.L) && cross == s.t && s.a <= along && along <= s.b)
        lo = min(lo, along - LI[s.L].pad), hi = max(hi, along + LI[s.L].pad);
    }
    for (int side : {-1, 1}) {
      int track = trackStep(s.L, s.t, side);
      if (abs(track - s.t) != rule::pitch[s.L] * KS)
        continue;
      allNearby(view, s.L, track, lo - overlap, hi + overlap, [&](Iv v) {
        if (v.physical && v.net < 0 && !isHalo(v.net) && v.net != fixedOwner(id) &&
            rule::shortOverlap(s.L, lo, hi, v.lo, v.hi))
          out.insert({s.L, s.t, track, v.lo, v.hi});
        return true;
      });
    }
  }
  return out;
}
namespace {
// An edit of net id is accepted when it leaves no more unfitted landings
// than `previous` allows (fewer for the net being repaired, no more for a
// neighbor), no new floating conductor, no new short run beside fixed
// metal and no rule error that the net did not have before.
AcceptTree acceptFor(int id, const set<Witness> &before, bool fewer) {
  size_t previous = landingErrors(id, layouts[id]).size();
  const int floating = floatingConductors(id, treeNet(id, layouts[id]));
  auto shortRuns = shortRunsBesideFixed(id, layouts[id]);
  return [=](const Tree &t, const View &after) {
    size_t now = landingErrors(id, t).size();
    if ((fewer ? now >= previous : now > previous) || floatingConductors(id, treeNet(id, t)) > floating)
      return false;
    for (const auto &r : shortRunsBesideFixed(id, t))
      if (!shortRuns.count(r))
        return false;
    for (const auto &errors : {windowErrors(id, t, after), physicalErrors(id, t, after)})
      for (auto e : errors)
        if (!before.count(e))
          return false;
    return true;
  };
}
// The last resort for a landing that no edit of its own net lands: a
// neighbor's M6/M7 beside the cut takes the space a rejoin through M7
// needs. Take that neighbor's M6/M7 runs within four M6 pitches of the
// cut out (with the cuts on them), repair the landing, then rejoin the
// neighbor locally under its own acceptance (no new unfitted landing,
// floating conductor or rule error). Neighbors go nearest first; when the
// neighbor does not rejoin, both nets are put back.
bool clearNeighbor(int id, Via v, const AcceptTree &accept, vector<int> &edited) {
  static const Patch empty;
  const View board{empty, empty};
  const int reach = 4 * rule::pitch[m6] * KS;
  vector<pair<long long, int>> order;
  for (int n = 0; n < int(layouts.size()); ++n) {
    if (n == id)
      continue;
    long long best = LLONG_MAX;
    for (const auto &s : layouts[n].runs)
      if (s.L == m6 || s.L == m6 + 1) {
        int dt = abs(s.t - cross(s.L, v)), at = along(s.L, v), da = at < s.a ? s.a - at : at > s.b ? at - s.b : 0;
        if (dt <= reach && da <= reach)
          best = min(best, (long long)dt + da);
      }
    if (best != LLONG_MAX)
      order.push_back({best, n});
  }
  sort(order.begin(), order.end());
  const Tree mine = layouts[id];
  for (auto [distance, n] : order) {
    const Tree theirs = layouts[n];
    auto before = windowErrors(n, theirs, board);
    before.merge(physicalErrors(n, theirs, board));
    auto rejoin = acceptFor(n, before, false);
    Tree cleared = theirs;
    vector<Seg> taken;
    for (int i = int(cleared.runs.size()) - 1; i >= 0; --i) {
      const Seg s = cleared.runs[i];
      if (s.L != m6 && s.L != m6 + 1)
        continue;
      int at = along(s.L, v);
      if (abs(s.t - cross(s.L, v)) > reach || s.a > at + reach || s.b < at - reach)
        continue;
      taken.push_back(s);
      cleared.runs.erase(cleared.runs.begin() + i);
    }
    cleared.cuts.erase(remove_if(cleared.cuts.begin(), cleared.cuts.end(),
                                 [&](Via c) {
                                   return (c.k == m6 || c.k == m6 + 1 || c.k == m6 + 2) &&
                                          any_of(taken.begin(), taken.end(), [&](Seg s) { return touches(s, c); });
                                 }),
                       cleared.cuts.end());
    // The rest of the neighbor stays: its pieces next to the gap are where
    // the rejoin starts.
    if (components(n, cleared) > 2)
      continue;
    publish({{n, cleared}});
    bool joined = false;
    if (openLanding(id, v, true, accept, true)) {
      const int radius = 8 * rule::pitch[m6] * KS;
      for (int scale : {1, 2, 4})
        for (int top : {3, MAXL})
          joined = joined || bridgeNear(n, v, scale * radius, top, layouts[n], Via{-1, 0, 0}, {}, 256, rejoin, true);
    }
    if (joined) {
      edited.push_back(n);
      return true;
    }
    publish({{id, mine}, {n, theirs}});
  }
  return false;
}
} // namespace
set<Witness> landingErrors(int id, const Tree &t) {
  set<Witness> out;
  for (auto v : blockedLandings(id, t))
    out.insert({m6, v.x / KS, v.y / KS, unfittedLanding});
  return out;
}
bool repairLanding(int id, Witness w, const set<Witness> &before, bool wide, vector<int> *edited) {
  // Opening a wire can strand the part beyond the gap: an edit leaves no
  // conductor that reaches no terminal, where there was none.
  auto accept = acceptFor(id, before, true);
  Via v{m6, w.track * KS, w.along * KS};
  // Last, the wide pass lets the rejoin re-enter the opened M6 span (a
  // short run there to a V6) under the exact polygon check, and then edits
  // a neighbor locally.
  vector<int> none;
  return wide ? openLanding(id, v, true, accept) || openLanding(id, v, true, accept, true) ||
                    clearNeighbor(id, v, accept, edited ? *edited : none)
              : openLanding(id, v, false, accept) || closureMoves(id, w, accept);
}
// Local closure of unfitted V5 landings after fitV5Ends: a landing
// witness per V5 that no flush M6 end can take. Returns the repaired nets.
vector<int> closeLandings() {
  if (FLUSH < 0)
    return {};
  struct United {
    United() { unitedCorners = true; }
    ~United() { unitedCorners = false; }
  } united;
  static const Patch empty;
  View view{empty, empty};
  vector<int> repaired;
  bool wide = false;
  // A sweep ends only on a scan with no witness or with no repair: an edit
  // that resolves one witness can leave a new one on the net. Each sweep
  // after a repair must find fewer witnesses than the one before, so
  // closure takes at most as many sweeps as it first finds witnesses.
  size_t last = SIZE_MAX;
  bool widened = false;
  for (int pass = 0;; ++pass) {
    vector<set<Witness>> errors(layouts.size());
#pragma omp parallel for schedule(dynamic, 64)
    for (int id = 0; id < int(layouts.size()); ++id) {
      const auto &t = layouts[id];
      auto v5 = [](Via c) { return c.k == m6; };
      if (any_of(t.cuts.begin(), t.cuts.end(), v5) ||
          any_of(NETS[id].leadCuts.begin(), NETS[id].leadCuts.end(), v5))
        errors[id] = landingErrors(id, t);
    }
    size_t total = 0;
    for (const auto &e : errors)
      total += e.size();
    if (!total || (total >= last && !widened))
      break;
    last = total;
    widened = false;
    int fixed = 0, remaining = 0;
    for (int id = 0; id < int(layouts.size()); ++id)
      for (auto w : errors[id]) {
        if (!landingErrors(id, layouts[id]).count(w))
          continue;
        auto before = windowErrors(id, layouts[id], view);
        before.merge(physicalErrors(id, layouts[id], view));
        if (repairLanding(id, w, before, wide, &repaired)) {
          ++fixed;
          repaired.push_back(id);
        } else
          ++remaining;
      }
    cerr << "[landing closure] sweep " << pass << " resolved " << fixed << " remaining " << remaining << "\n";
    // Where the local boxes are exhausted, search wider once per witness.
    if (!fixed) {
      if (wide)
        break;
      wide = widened = true;
    }
  }
  sort(repaired.begin(), repaired.end());
  repaired.erase(unique(repaired.begin(), repaired.end()), repaired.end());
  return repaired;
}
void refitLandings(vector<int> repaired) {
  // The repaired nets, and every net whose V5 a later neighbor's landing
  // has since unblocked.
  auto standard = standardLandings();
  repaired.insert(repaired.end(), standard.begin(), standard.end());
  sort(repaired.begin(), repaired.end());
  repaired.erase(unique(repaired.begin(), repaired.end()), repaired.end());
  if (!repaired.empty())
    fitV5Ends(&repaired);
}
vector<int> standardLandings() {
  // Without a flush cut layer in the LEF (FLUSH < 0) a standard cut is the
  // only form: nothing to land flush, and no default to count.
  if (FLUSH < 0)
    return {};
  vector<char> has(layouts.size());
#pragma omp parallel for schedule(dynamic, 256)
  for (int id = 0; id < int(layouts.size()); ++id) {
    auto standard = [](Via c) { return c.k == m6 && c.form == ViaForm::standard; };
    has[id] = any_of(layouts[id].cuts.begin(), layouts[id].cuts.end(), standard) ||
              any_of(NETS[id].leadCuts.begin(), NETS[id].leadCuts.end(), standard);
  }
  vector<int> ids;
  for (int id = 0; id < int(layouts.size()); ++id)
    if (has[id])
      ids.push_back(id);
  return ids;
}
int unfittedLandings() {
  int count = 0;
  for (int id : standardLandings())
    for (const auto *cuts : {&layouts[id].cuts, &NETS[id].leadCuts})
      for (auto v : *cuts)
        if (v.k == m6 && v.form == ViaForm::standard && ++count <= 8)
          cerr << "[V5 unfitted] " << NETS[id].name << " at " << v.y / KS << " " << v.x / KS << "\n";
  return count;
}
} // namespace brx
