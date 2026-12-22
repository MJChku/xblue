// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/constructor.hpp"
#include "brx/interval_bridge.hpp"
#include "brx/physical.hpp"
#include "brx/polygon_fit.hpp"

namespace {
// An unconnected component may leave through a different pin site.
// Its own provisional cuts must not veto that replacement. The real
// metal and every other component's reservations remain on the board.
class PendingEscapes {
  struct Claim {
    int terminal, column;
    Cand original;
  };
  int id;
  vector<Claim> claims;

public:
  PendingEscapes(int owner, const vector<int> &groups) : id(owner) {
    auto &terms = NETS[id].terms;
    for (int u = 0; u < int(groups.size()); ++u) {
      auto &t = terms[u];
      if (t.chosen >= 0 || t.escapeColumn < 0)
        continue;
      auto a = t.acc.front();
      claims.push_back({u, t.escapeColumn, a});
      CUT[1].del(a.x, t.escapeColumn, id, true);
      if (a.via == 0)
        CUT[0].del(a.x, a.y, id, true);
      t.escapeColumn = -1;
    }
  }
  ~PendingEscapes() {
    for (const auto &c : claims) {
      auto &t = NETS[id].terms[c.terminal];
      auto a = t.acc.front();
      if (!brx::same(a, c.original))
        continue;
      t.escapeColumn = c.column;
      CUT[1].add(a.x, c.column, id, true);
      if (a.via == 0)
        CUT[0].add(a.x, a.y, id, true);
    }
  }
};
void sites(vector<Anchor> &out, int id, int u) {
  const auto &t = NETS[id].terms[u];
  if (t.ioL >= 0) {
    out.push_back({u, t.ioL, t.iot, t.ioa, {0, 0, -1}});
    return;
  }
  auto add = [&](Cand a) {
    if (a.via == 2 || CUT[0].check(a.x, a.y, id) >= 0)
      out.push_back({u, 0, a.x, a.y, a});
  };
  for (auto a : t.acc)
    add(a);
  for (auto a : t.refineAccess)
    if (none_of(t.acc.begin(), t.acc.end(), [&](Cand b) { return brx::same(a, b); }))
      add(a);
}
void selectTerm(Net &n, const Anchor &s) {
  if (s.terminal < 0)
    return;
  auto &t = n.terms[s.terminal];
  if (t.chosen >= 0) {
    if (t.ioL < 0 && !brx::same(t.acc[t.chosen], s.access) &&
        none_of(n.additionalAccess.begin(), n.additionalAccess.end(), [&](const auto &other) {
          return other.first == s.terminal && brx::same(other.second, s.access);
        }))
      n.additionalAccess.emplace_back(s.terminal, s.access);
    return;
  }
  t.chosen = 0;
  if (t.ioL < 0)
    t.acc = {s.access};
}
bool commitBridge(int id, size_t componentCount, JoiningPath &path, array<size_t, NL + 2> &rejected) {
  auto &n = NETS[id];
  Net trial = n;
  for (const auto &s : {path.from, path.to}) {
    selectTerm(trial, s);
    if (s.terminal >= 0 && n.terms[s.terminal].ioL < 0 && s.access.via == 0 &&
        CUT[0].check(s.access.x, s.access.y, id) == 0)
      path.cuts.push_back({0, s.access.x, s.access.y});
  }
  // Give the new branch its final area and endcaps before it owns any
  // metal. A failed fit returns control to the two stationary search waves.
  brx::Patch edit;
  auto &shape = edit[id];
  shape.runs = n.segs;
  shape.cuts = n.vias;
  for (const auto &t : trial.terms)
    shape.pins.push_back(t.ioL < 0 && t.chosen >= 0 ? t.acc[t.chosen] : Cand{0, 0, -1});
  // Fit the physical union. Overlapping halves of the meeting interval
  // and existing wire do not have separate endcaps or minimum areas.
  auto existing = brx::mergeRuns(n.segs);
  shape.runs.insert(shape.runs.end(), path.runs.begin(), path.runs.end());
  shape.cuts.insert(shape.cuts.end(), path.cuts.begin(), path.cuts.end());
  shape.runs = brx::mergeRuns(move(shape.runs));
  size_t first = partition(shape.runs.begin(), shape.runs.end(),
                           [&](Seg s) {
                             auto i = lower_bound(existing.begin(), existing.end(), s,
                                                  [](Seg a, Seg b) { return brx::key(a) < brx::key(b); });
                             return i != existing.end() && brx::key(*i) == brx::key(s);
                           }) -
                 shape.runs.begin();
  static const brx::Patch empty;
  brx::View view{empty, edit};
  for (int pass = 0; pass < 8; ++pass) {
    bool changed = false;
    for (size_t i = first; i < shape.runs.size(); ++i) {
      auto &run = shape.runs[i];
      Seg previous = run;
      if (!brx::fitPolygon(id, run, view)) {
        ++rejected[run.L];
        return false;
      }
      changed |= brx::key(previous) != brx::key(run);
    }
    if (!changed)
      break;
    if (pass == 7) {
      ++rejected[NL];
      return false;
    }
  }
  path.runs.assign(shape.runs.begin() + first, shape.runs.end());
  trial.segs.insert(trial.segs.end(), path.runs.begin(), path.runs.end());
  size_t before = trial.vias.size();
  auto equal = [](Via a, Via b) { return a.k == b.k && a.x == b.x && a.y == b.y; };
  for (auto c : path.cuts)
    if (none_of(trial.vias.begin(), trial.vias.end(), [&](Via v) { return equal(c, v); }))
      trial.vias.push_back(c);
  auto after = terminalGroups(id, trial);
  if (set<int>(after.begin(), after.end()).size() >= componentCount) {
    ++rejected[NL + 1];
    return false;
  }
  // Only now change the construction board. Until this point every trial
  // reads the same metal, landing reservations and cut grid.
  for (auto s : path.runs) {
    OCC[s.L].add(s.t, s.a - LI[s.L].pad, s.b + LI[s.L].pad, id);
    trial.routingTop = max(trial.routingTop, s.L);
  }
  for (size_t i = before; i < trial.vias.size(); ++i) {
    auto v = trial.vias[i];
    if (!CUT[v.k].check(v.x, v.y, id))
      CUT[v.k].add(v.x, v.y, id);
  }
  for (auto site : {path.from, path.to}) {
    if (site.terminal < 0)
      continue;
    auto &t = n.terms[site.terminal];
    if (t.ioL >= 0 || t.chosen >= 0)
      continue;
    auto a = t.acc.front(), b = site.access;
    if (a.x == b.x && a.y == b.y && a.via == b.via)
      continue;
    if (t.escapeColumn >= 0) {
      CUT[1].del(a.x, t.escapeColumn, id, true);
      if (!a.via)
        CUT[0].del(a.x, a.y, id, true);
      trial.terms[site.terminal].escapeColumn = -1;
    }
    OCC[0].del(a.x, a.y - LI[0].pad, a.y + LI[0].pad, id);
  }
  n = move(trial);
  return true;
}
bool bridge(int id, const vector<int> &groups, bool diagnose) {
  auto &n = NETS[id];
  map<int, int> counts;
  for (int g : groups)
    ++counts[g];
  const auto lines = componentRuns(id, n);
  vector<pair<int, int>> work;
  for (auto [group, count] : counts)
    work.emplace_back(count, group);
  sort(work.begin(), work.end());
  // Two components have the same crossing problem from either end.
  if (work.size() == 2)
    work.resize(1);
  for (auto [count, focus] : work) {
    PendingEscapes alternatives(id, groups);
    vector<Anchor> ends[2];
    for (int u = 0; u < int(groups.size()); ++u)
      sites(ends[groups[u] != focus], id, u);
    for (auto [s, g] : lines)
      if (counts.count(g)) {
        for (int a : {s.a + (s.b - s.a) / 2, s.a, s.b})
          ends[g != focus].push_back({-1, s.L, s.t, a / KS * KS, {0, 0, -1}});
      }
    JoiningPath path;
    size_t candidates = 0;
    array<size_t, NL + 2> rejected{};
    auto accept = [&](JoiningPath &candidate) {
      ++candidates;
      return commitBridge(id, counts.size(), candidate, rejected);
    };
    size_t quota = max<size_t>(2048, 64 * n.terms.size());
    if (intervalBridge(id, n.routingTop, ends[0], ends[1], path, accept, quota) ||
        (n.routingTop < MAXL && intervalBridge(id, MAXL, ends[0], ends[1], path, accept, quota)))
      return true;
    // When a complete interval path fails polygon fitting, other paths can
    // inherit the same bad predecessor. Reject an unfittable prefix before it
    // claims the next free interval, so the opposite entrance remains usable.
    static const brx::Patch empty;
    brx::View board{empty, empty};
    auto passable = [&](Seg seg) { return brx::fitPolygon(id, seg, board); };
    if (diagnose && intervalBridge(id, MAXL, ends[0], ends[1], path, accept, SIZE_MAX, passable))
      return true;
    if (diagnose) {
      for (int side : {0, 1})
        if (openBridgeEscape(id, ends[side], [&](const Anchor &opened) {
              return intervalBridge(id, MAXL, {opened}, ends[1 - side], path, accept,
                                    max<size_t>(8192, n.terms.size() * 256), passable);
            }))
          return true;
    }
    if (diagnose) {
      cerr << "[bridge] component " << focus << " candidate joins " << candidates
           << " fit M2..M7, convergence, connectivity";
      for (auto value : rejected)
        cerr << " " << value;
      cerr << "\n";
      for (auto s : ends[0]) {
        if (s.terminal < 0)
          continue;
        int low, high;
        const auto &ly = LI[s.layer];
        if (OCC[s.layer].reach(s.track, s.along, ly.pad, id, 0, ly.vert ? DIEY : DIEX, low, high))
          cerr << "[bridge] terminal " << s.terminal << " M" << s.layer + 2 << " track " << s.track / KS
               << " at " << s.along / KS << " free " << low / KS << ".." << high / KS << "\n";
        else
          cerr << "[bridge] terminal " << s.terminal << " M" << s.layer + 2 << " track " << s.track / KS
               << " at " << s.along / KS << " blocked landing\n";
      }
    }
  }
  return false;
}
} // namespace
bool joinComponents(int id, bool diagnose) {
  auto &n = NETS[id];
  for (;;) {
    auto groups = terminalGroups(id, n);
    int root = groups.front();
    if (all_of(groups.begin(), groups.end(), [&](int g) { return g == root; })) {
      n.opens = 0;
      n.inTree.assign(groups.size(), 1);
      Router r;
      r.releaseNet(id);
      return true;
    }
    if (bridge(id, groups, diagnose))
      continue;
    // A subsequent local shove must start from the physical driver component.
    if (diagnose) {
      cerr << "[bridge] " << n.name << " terminal components";
      for (size_t u = 0; u < groups.size(); ++u)
        cerr << " " << u << "=" << groups[u] << "(" << n.terms[u].chosen << ")";
      cerr << "\n";
    }
    if (n.drv >= 0)
      root = groups[n.drv];
    n.opens = 0;
    n.inTree.resize(groups.size());
    for (int u = 0; u < int(groups.size()); ++u) {
      n.inTree[u] = groups[u] == root;
      if (n.inTree[u])
        continue;
      ++n.opens;
      if (diagnose) {
        const auto &t = n.terms[u];
        cerr << "[bridge] component " << groups[u] << " terminal " << u << " M" << max(t.ioL, 0) + 2 << " at "
             << termY(t, 0) / KS << " " << termX(t, 0) / KS << " candidates " << t.refineAccess.size()
             << "\n";
      }
    }
    return false;
  }
}
void completeGeometry(const vector<int> &order) {
  constexpr size_t batch = 2048;
  vector<char> disconnected(batch);
  for (size_t first = 0; first < order.size(); first += batch) {
    size_t count = min(batch, order.size() - first);
#pragma omp parallel for schedule(static) if(count >= 256)
    for (size_t i = 0; i < count; ++i) {
      int id = order[first + i];
      const auto &net = NETS[id];
      disconnected[i] = net.terms.size() >= 2 && (net.opens || !terminalsJoined(id, net));
    }
    // A bridge may shove a neighbor. Retest later nets in this batch on
    // the live board after the first repair, in the original routing order.
    bool changed = false;
    for (size_t i = 0; i < count; ++i) {
      int id = order[first + i];
      const auto &net = NETS[id];
      if (changed ? net.terms.size() < 2 || (!net.opens && terminalsJoined(id, net)) : !disconnected[i])
        continue;
      if (!joinComponents(id, true))
        throw runtime_error("no legal bridge between terminal components on " + net.name);
      changed = true;
    }
  }
}
