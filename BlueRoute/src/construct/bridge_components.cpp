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
// A halo is a claim on the tracks beside a clock or NDR net's wire
// (releaseNet), not metal. A component that no bridge reaches on the
// claimed board may cross other nets' coupling halos, which no spacing rule
// requires. An NDR net's halo keeps the rule's double spacing and stays.
// While the halos are lifted their owners are frozen (no shove moves them),
// so every halo stretch the bridge leaves clear is claimed again where it
// was; an owner whose runs did change anyway claims its halo again from
// its present geometry.
class LiftedHalos {
  vector<pair<int, array<int, 4>>> lifted;
  vector<pair<int, vector<Seg>>> owners;
  // A hard NDR net lifts only its soft taper halos (the halos of its rule
  // stay), with the other nets' coupling halos.
  static vector<array<int, 4>> &halos(int ni) { return hardNdr(ni) ? NETS[ni].taperHaloIv : NETS[ni].haloIv; }

public:
  explicit LiftedHalos(int id) {
    for (int ni = 0; ni < int(NETS.size()); ++ni) {
      auto &N = NETS[ni];
      if (ni == id || halos(ni).empty() || (N.ndr && !hardNdr(ni)))
        continue;
      for (const auto &h : halos(ni)) {
        OCC[h[0]].del(h[1], h[2], h[3], ni);
        lifted.push_back({ni, h});
      }
      halos(ni).clear();
      owners.push_back({ni, N.segs});
      frozenNets.resize(NETS.size());
      frozenNets[ni] = 1;
    }
  }
  bool empty() const { return lifted.empty(); }
  ~LiftedHalos() {
    vector<Iv> other;
    for (const auto &[ni, h] : lifted) {
      auto [L, t, lo, hi] = h;
      const int S = OCC[L].S;
      other.clear();
      OCC[L].conflicts(t, lo, hi, ni, other);
      sort(other.begin(), other.end(), [](const Iv &a, const Iv &b) { return a.lo < b.lo; });
      int a = lo;
      auto claim = [&, L = L, t = t, ni = ni](int b) {
        if (a < b) {
          OCC[L].add(t, a, b, ni, true, true);
          halos(ni).push_back({L, t, a, b});
        }
      };
      for (const auto &iv : other) {
        claim(min(hi, iv.lo - S));
        a = max(a, iv.hi + S);
      }
      claim(hi);
    }
    for (const auto &[ni, segs] : owners) {
      frozenNets[ni] = 0;
      auto &N = NETS[ni];
      auto same = [](const Seg &x, const Seg &y) { return brx::key(x) == brx::key(y); };
      if (segs.size() == N.segs.size() && equal(segs.begin(), segs.end(), N.segs.begin(), same))
        continue;
      if (hardNdr(ni)) {
        brx::reclaimNdrHalos(ni);
        continue;
      }
      for (const auto &h : N.haloIv)
        OCC[h[0]].del(h[1], h[2], h[3], ni);
      N.haloIv.clear();
      N.haloN = 0;
      Router().releaseNet(ni);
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
bool commitBridge(int id, size_t componentCount, JoiningPath &path, array<size_t, NLMAX + 2> &rejected) {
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
  shape.jogs = n.wjogs;
  shape.jogs.insert(shape.jogs.end(), path.jogs.begin(), path.jogs.end());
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
  if (!path.jogs.empty() && !brx::jogPadsClear(id, shape, view)) {
    ++rejected[NL];
    return false;
  }
  path.runs.assign(shape.runs.begin() + first, shape.runs.end());
  trial.segs.insert(trial.segs.end(), path.runs.begin(), path.runs.end());
  for (auto j : path.jogs) {
    trial.wjogs.push_back(j);
    trial.wjogAt.push_back(trial.segs.size() - 1);
  }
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
  jogPads(path.runs, path.jogs, [&](int L, int t, int lo, int hi) { OCC[L].add(t, lo, hi, id); });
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
// BRX_BRIDGEDIAG: the first crossings out of a trapped component's sites.
void dumpEscape(int id, const vector<Anchor> &sites) {
  auto who = [&](int L, int t, int lo, int hi) {
    vector<Iv> c;
    OCC[L].conflicts(t, lo, hi, id, c);
    string out;
    for (auto &iv : c)
      out += " " + (iv.net >= 0 ? NETS[iv.net].name : to_string(iv.net)) + ":" + to_string(iv.lo / KS) + "-" +
             to_string(iv.hi / KS) + (iv.physical ? "" : "e");
    return out;
  };
  for (const auto &s : sites) {
    if (s.terminal < 0 || s.layer != 0)
      continue;
    int low, high, l = s.layer;
    if (!OCC[l].reach(s.track, s.along, LI[l].pad, id, 0, LI[l].vert ? DIEY : DIEX, low, high)) {
      cerr << "[bdiag] site " << s.track / KS << "," << s.along / KS << " blocked:"
           << who(l, s.track, s.along - LI[l].pad, s.along + LI[l].pad) << "\n";
      continue;
    }
    cerr << "[bdiag] site " << s.track / KS << "," << s.along / KS << " L0 " << low / KS << ".." << high / KS << "\n";
    for (int t = trackCeil(1, low); onTrack(1, t) && t <= high; t = trackStep(1, t, 1)) {
      int x = s.track, y = t; // layer 0 tracks are x (construction axes)
      if (!LI[0].vert)
        swap(x, y);
      int c = CUT[1].check(x, y, id);
      cerr << "[bdiag]   col " << t / KS << " cut1=" << c << (CUT[1].excluded(x, y) ? " excl" : "")
           << (CUT[1].sharedConflict(x, y, id) ? " shared" : "");
      int lo1, hi1;
      if (c >= 0) {
        if (OCC[1].reach(t, s.track, LI[1].pad, id, 0, LI[1].vert ? DIEY : DIEX, lo1, hi1))
          cerr << " L1 " << lo1 / KS << ".." << hi1 / KS;
        else
          cerr << " L1 blocked:" << who(1, t, s.track - LI[1].pad, s.track + LI[1].pad);
      }
      cerr << "\n";
    }
  }
}
// Every occupancy interval and cut of layers 0..2 within r of (x, y) (construction axes).
void dumpArea(int id, int x, int y, int r) {
  auto name = [&](int net) { return net == id ? string("SELF") : net >= 0 ? NETS[net].name : to_string(net); };
  for (int L = 0; L < min(NL, 3); ++L) {
    int t0 = LI[L].vert ? x : y, a0 = LI[L].vert ? y : x;
    for (int t = trackCeil(L, t0 - r); onTrack(L, t) && t <= t0 + r; t = trackStep(L, t, 1)) {
      vector<Iv> c;
      OCC[L].conflicts(t, a0 - r, a0 + r, -3, c);
      cerr << "[area] L" << L << " t" << t / KS << ":";
      sort(c.begin(), c.end(), [](const Iv &a, const Iv &b) { return a.lo < b.lo; });
      for (auto &iv : c)
        cerr << " " << name(iv.net) << ":" << iv.lo / KS << "-" << iv.hi / KS << (iv.physical ? "" : "e");
      cerr << "\n";
    }
  }
  for (int k = 0; k < min(NL, 3); ++k) {
    cerr << "[area] cut" << k << ":";
    for (int i = max(0, (x - r) >> CUT[k].sh); i <= min(CUT[k].nx - 1, (x + r) >> CUT[k].sh); ++i)
      for (int j = max(0, (y - r) >> CUT[k].sh); j <= min(CUT[k].ny - 1, (y + r) >> CUT[k].sh); ++j)
        for (auto &c : CUT[k].cells[size_t(i) * CUT[k].ny + j])
          if (abs(c.x - x) <= r && abs(c.y - y) <= r)
            cerr << " " << name(c.net) << "@" << c.x / KS << "," << c.y / KS << (c.provisional ? "p" : "");
    cerr << "\n";
  }
}
// The last resort: the interval search with wrong-way jogs where the layer
// takes them (rule::wrongWayJogs), from each component.
bool jogBridge(int id, const vector<int> &groups) {
  auto &n = NETS[id];
  map<int, int> counts;
  for (int g : groups)
    ++counts[g];
  const auto lines = componentRuns(id, n);
  static const brx::Patch empty;
  brx::View board{empty, empty};
  auto passable = [&](Seg seg) { return brx::fitPolygon(id, seg, board); };
  for (auto [focus, count] : counts) {
    PendingEscapes alternatives(id, groups);
    vector<Anchor> ends[2];
    for (int u = 0; u < int(groups.size()); ++u)
      sites(ends[groups[u] != focus], id, u);
    for (auto [s, g] : lines)
      if (counts.count(g))
        for (int a : {s.a + (s.b - s.a) / 2, s.a, s.b})
          ends[g != focus].push_back({-1, s.L, s.t, a / KS * KS, {0, 0, -1}});
    JoiningPath path;
    array<size_t, NLMAX + 2> rejected{};
    auto accept = [&](JoiningPath &candidate) { return commitBridge(id, counts.size(), candidate, rejected); };
    bool joined = intervalBridge(id, MAXL, ends[0], ends[1], path, accept, SIZE_MAX, passable, true);
    // Then from an escape opened by shoving (openBridgeEscape), with jogs.
    for (int side = 0; side < 2 && !joined; ++side)
      joined = openBridgeEscape(id, ends[side], [&](const Anchor &opened) {
        return joinOpenedEscape(id, opened, ends[1 - side], path, accept, passable, true);
      });
    if (joined) {
      cerr << "[jogbridge] " << n.name << " jogs " << path.jogs.size();
      for (auto j : path.jogs)
        cerr << " L" << j.L << "@" << j.a / KS << ":" << j.t1 / KS << "-" << j.t2 / KS;
      cerr << "\n";
      return true;
    }
    if (counts.size() == 2)
      break;
  }
  return false;
}
// Clip each component's metal to the nearest gap. In a die-wide wave,
// a long empty track can enqueue thousands of crossings before it even
// reaches the two pins it is trying to join.
bool localBridge(int id, int focus, const map<int, int> &counts, const vector<ComponentRun> &lines,
                 const vector<Anchor> (&ends)[2], JoiningPath &path,
                 const function<bool(JoiningPath &)> &accept) {
  struct Site {
    int x0, y0, x1, y1;
  };
  auto boxOf = [](int l, int t, int a, int b) {
    return LI[l].vert ? Site{t, a, t, b} : Site{a, t, b, t};
  };
  vector<Site> boxes[2];
  for (int i : {0, 1})
    for (auto &s : ends[i])
      if (s.terminal >= 0)
        boxes[i].push_back(boxOf(s.layer, s.track, s.along, s.along));
  for (auto [s, g] : lines)
    if (counts.count(g))
      boxes[g != focus].push_back(boxOf(s.L, s.t, s.a, s.b));
  long long best = LLONG_MAX;
  array<int, 4> gap{};
  for (auto a : boxes[0])
    for (auto b : boxes[1]) {
      int x = clamp(b.x0, a.x0, a.x1), y = clamp(b.y0, a.y0, a.y1);
      int xx = clamp(x, b.x0, b.x1), yy = clamp(y, b.y0, b.y1);
      long long d = llabs(x - xx) + llabs(y - yy);
      if (d < best) {
        best = d;
        gap = {min(x, xx), min(y, yy), max(x, xx), max(y, yy)};
      }
    }
  if (best == LLONG_MAX)
    return false;
  static const brx::Patch empty;
  brx::View board{empty, empty};
  auto passable = [&](Seg s) { return brx::fitPolygon(id, s, board); };
  for (int margin : {gcellSize / 2, 2 * gcellSize}) {
    array<int, 4> box{max(0, gap[0] - margin), max(0, gap[1] - margin),
                      min(DIEX, gap[2] + margin), min(DIEY, gap[3] + margin)};
    vector<Anchor> clipped[2];
    for (int i : {0, 1})
      for (auto &s : ends[i]) {
        auto pt = boxOf(s.layer, s.track, s.along, s.along);
        if (s.terminal >= 0 && pt.x0 >= box[0] && pt.x0 <= box[2] && pt.y0 >= box[1] && pt.y0 <= box[3])
          clipped[i].push_back(s);
      }
    for (auto [s, g] : lines) {
      if (!counts.count(g))
        continue;
      int axis = LI[s.L].vert ? 1 : 0, cross = 1 - axis;
      if (s.t < box[cross] || s.t > box[cross + 2])
        continue;
      int lo = max(s.a, box[axis]), hi = min(s.b, box[axis + 2]);
      if (lo <= hi)
        for (int a : {clamp(gap[axis], lo, hi), lo, hi})
          clipped[g != focus].push_back({-1, s.L, s.t, a / KS * KS, {0, 0, -1}});
    }
    size_t quota = min<size_t>(bridgeCap, max(8192LL, 16 * repairSpan(NETS[id])));
    if (intervalBridge(id, MAXL, clipped[0], clipped[1], path, accept, quota, {}, false, &box) ||
        intervalBridge(id, MAXL, clipped[0], clipped[1], path, accept, quota, passable, false, &box) ||
        intervalBridge(id, MAXL, clipped[0], clipped[1], path, accept, quota, passable, true, &box))
      return true;
  }
  return false;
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
    array<size_t, NLMAX + 2> rejected{};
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
    static const bool timing = getenv("BRX_BRIDGETIME");
    double t0 = timing ? now() : 0;
    if (diagnose && localBridge(id, focus, counts, lines, ends, path, accept))
      return true;
    if (diagnose && intervalBridge(id, MAXL, ends[0], ends[1], path, accept, SIZE_MAX, passable))
      return true;
    double t1 = timing ? now() : 0;
    if (diagnose && timing)
      cerr << "[btime] " << n.name << " unbounded search " << t1 - t0 << " s steps " << bridgeSteps << "\n";
    if (diagnose) {
      for (int side : {0, 1})
        if (openBridgeEscape(id, ends[side], [&](const Anchor &opened) {
              return joinOpenedEscape(id, opened, ends[1 - side], path, accept, passable);
            }))
          return true;
      if (timing)
        cerr << "[btime] " << n.name << " opened escapes " << now() - t1 << " s steps " << bridgeSteps << "\n";
    }
    if (diagnose) {
      cerr << "[bridge] component " << focus << " candidate joins " << candidates
           << " fit M2..M7, convergence, connectivity";
      for (int i = 0; i < NL + 2; ++i)
        cerr << " " << rejected[i];
      cerr << "\n";
      if (getenv("BRX_BRIDGEDIAG")) {
        dumpEscape(id, ends[0]);
        cerr << "[bdiag] other side\n";
        dumpEscape(id, ends[1]);
        for (auto &s : ends[0])
          if (s.terminal >= 0 && s.layer == 0) {
            int x = s.track, y = s.along;
            if (!LI[0].vert)
              swap(x, y);
            dumpArea(id, x, y, 3 * LI[1].tp);
            break;
          }
      }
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
// Describe the nearest physical wire or hard spacing claim of each NDR
// owner in the pin's local escape window. The caller also reports pins
// outside any such window so that ordinary access failures remain visible.
string escapeWindow(int id, const Term &pin) {
  int x = termX(pin, 0), y = termY(pin, 0);
  ostringstream out;
  out << " DEF ( " << (TRANSPOSED ? x : y) / KS << " " << (TRANSPOSED ? y : x) / KS
      << " ) NDR metal/halos within four pitches";
  bool found = false;
  for (int l = 0; l < min(NL, 3); ++l) {
    int tr = LI[l].vert ? x : y, at = LI[l].vert ? y : x;
    const int radius = 4 * LI[l].tp;
    map<int, tuple<int, int, int, int, bool>> nearest;
    for (int t = trackCeil(l, tr - radius); onTrack(l, t) && t <= tr + radius; t = trackStep(l, t, 1)) {
      vector<Iv> hits;
      OCC[l].conflicts(t, at - radius, at + radius, id, hits);
      for (auto iv : hits) {
        if (!hardNdr(iv.net) || (iv.halo && !iv.hard))
          continue;
        int distance = abs(t - tr) + max({0, iv.lo - at, at - iv.hi});
        auto value = make_tuple(distance, t, iv.lo, iv.hi, iv.halo);
        auto [entry, inserted] = nearest.emplace(iv.net, value);
        if (!inserted)
          entry->second = min(value, entry->second);
      }
    }
    for (auto &[owner, hit] : nearest) {
      auto [distance, track, lo, hi, halo] = hit;
      out << " " << LI[l].name << "=" << NETS[owner].name << (halo ? ":halo" : ":metal")
          << "@" << track / KS << "[" << lo / KS << "," << hi / KS << "]";
      found = true;
    }
  }
  if (!found)
    out << " none";
  return out.str();
}
MissingPinCuts missingPinCuts(const vector<int> &order, int failed) {
  MissingPinCuts error("uncontacted pin after bounded bridge search on " + NETS[failed].name);
  for (int id : order) {
    const auto &n = NETS[id];
    if (n.terms.size() < 2 || (id != failed && !n.opens))
      continue;
    for (int u : uncontactedPins(id, n))
      error.contacts[id][u] = escapeWindow(id, n.terms[u]);
  }
  return error;
}
// A pin and a facing M3 branch can be one short M2 stub apart. The
// interfering V2 belongs to the neighbour being moved, so check the cut
// on the trial board after the move.
bool joinFacingBranch(int id, const vector<int> &groups) {
  if (!rule::wrongWayJogs[0])
    return false;
  const auto &n = NETS[id];
  const auto lines = componentRuns(id, n);
  size_t componentCount = set<int>(groups.begin(), groups.end()).size();
  PendingEscapes held(id, groups);
  for (int u = 0; u < int(groups.size()); ++u) {
    if (n.terms[u].chosen >= 0)
      continue;
    vector<Anchor> starts;
    sites(starts, id, u);
    for (const auto &pin : starts) {
      if (pin.layer != 0)
        continue;
      // Inspect the nearest four branch rows on either side of the pin.
      for (auto [s, group] : lines) {
        if (s.L != 1 || group == groups[u] || pin.track < s.a || pin.track > s.b ||
            abs(pin.along - s.t) > 4 * LI[1].tp)
          continue;
        Seg stub{0, pin.track, min(pin.along, s.t), max(pin.along, s.t)};
        if (jogFacingEnd(id, stub, [&] {
              if (CUT[1].check(pin.track, s.t, id) < 0)
                return false;
              Anchor target{-1, 1, s.t, pin.track, {0, 0, -1}};
              JoiningPath path{pin, target, {stub}, {{1, pin.track, s.t}}, {}};
              array<size_t, NLMAX + 2> rejected{};
              return commitBridge(id, componentCount, path, rejected);
            }))
          return true;
      }
    }
  }
  return false;
}
} // namespace
bool joinComponents(int id, bool diagnose) {
  auto &n = NETS[id];
  bridgeSteps = 0;
  bridgeCap = diagnose ? max(65536LL, 4096 * repairSpan(n)) : SIZE_MAX;
  const auto previousCap = gWorkCap, previousWork = gWork;
  if (diagnose) {
    gWork = 0;
    gWorkCap = max(8192LL, 256 * repairSpan(n));
  }
  struct Uncap {
    long long cap, work;
    ~Uncap() {
      bridgeCap = SIZE_MAX;
      gWorkCap = cap;
      gWork = work;
    }
  } uncap{previousCap, previousWork};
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
    double t0 = now();
    if (diagnose && any_of(rule::wrongWayJogs, rule::wrongWayJogs + NL, [](bool b) { return b; }) &&
        jogBridge(id, groups))
      continue;
    if (diagnose && getenv("BRX_BRIDGETIME"))
      cerr << "[btime] " << n.name << " jog search " << now() - t0 << " s steps " << bridgeSteps << "\n";
    // Then across other nets' coupling halos, with the net's own search
    // budget.
    if (diagnose) {
      auto attempt = [&] {
        bridgeSteps = 0;
        return bridge(id, groups, true) ||
               (any_of(rule::wrongWayJogs, rule::wrongWayJogs + NL, [](bool b) { return b; }) &&
                jogBridge(id, groups));
      };
      auto acrossHalos = [&] {
        LiftedHalos halos(id);
        if (halos.empty() || !attempt())
          return false;
        cerr << "[bridge] " << n.name << " joined across coupling halos\n";
        return true;
      };
      bool joined = acrossHalos();
      // Last, every search again with waves that refuse a crossing whose
      // cut conflicts with their interval's entry cut (bridgeEntryCuts):
      // an early unbuildable dip can claim the free intervals every
      // buildable path needs (ng45 R0B0 net1706).
      if (!joined) {
        bridgeEntryCuts = true;
        struct Restore {
          ~Restore() { bridgeEntryCuts = false; }
        } restore;
        joined = attempt() || acrossHalos();
        if (joined)
          cerr << "[bridge] " << n.name << " joined with entry-cut waves\n";
      }
      if (joined || joinFacingBranch(id, groups))
        continue;
    }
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
      // A net no bridge joins goes on: the minimum-area fill can still
      // join it (cva6: a macro pin's stub grown to its minimum length
      // meets the rest), and the layout audit after it refuses any
      // terminal left disconnected.
      // Last, the net's repair again, from the tree joinComponents left
      // (rooted at the driver's component), attaching only to that tree: an
      // earlier repair may have counted a terminal joined to wire of a
      // component apart from it (ng45 L2S0 net1560), so the bridge had to
      // span the whole gap.
      bool joined = joinComponents(id, true);
      if (!joined && net.opens) {
        repairApart = true;
        struct Restore {
          ~Restore() { repairApart = false; }
        } restore;
        int preferred = NETS[id].routingTop;
        NETS[id].routingTop = MAXL;
        Router r;
        gWork = 0;
        gWorkCap = max(8192LL, 128 * repairSpan(net));
        r.routeNet(id, true);
        gWorkCap = 0;
        NETS[id].routingTop = preferred;
        for (auto s : NETS[id].segs)
          NETS[id].routingTop = max(NETS[id].routingTop, s.L);
        joined = joinComponents(id, true);
        if (joined)
          cerr << "[bridge] " << net.name << " joined after a repair attached to the tree only\n";
      }
      if (!joined) {
        cerr << "[open] no legal bridge between terminal components on " << net.name << "\n";
        if (!uncontactedPins(id, net).empty()) {
          // Minimum-area extension can close a gap on routing metal. It
          // cannot add the missing physical cut from a pin-only component.
          // No later bridge of a different net can supply that cut either.
          throw missingPinCuts(order, id);
        }
      }
      changed = true;
    }
  }
}
