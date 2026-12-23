// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/window_rules.hpp"
#include "brx/nearby.hpp"
#include "brx/closure_region.hpp"

namespace brx {
vector<Tree> layouts;
vector<unsigned> versions;
namespace {
struct FixedMetal {
  int track;
  Iv interval;
};
constexpr int stripes = 64;
struct FixedBins {
  vector<pair<size_t, size_t>> ends;
  vector<Iv> values;
  vector<CutRec> cuts;
};
array<array<FixedBins, stripes>, NL> snapshots;
size_t split(size_t n, int stripe) { return (n * stripe + stripes - 1) / stripes; }
int trackStripe(int l, int track) { return size_t(trackIdx(l, track)) * stripes / OCC[l].tn; }
// Keep nonadjacent cut stripes at least one full cut bucket apart.
int cutStripes(int k) { return min(stripes, max(1, CUT[k].nx / 2)); }
int cutStripe(int k, int x) { return size_t(x >> CUT[k].sh) * cutStripes(k) / CUT[k].nx; }

template <class Metal, class Cut>
void visitTree(const Tree &t, Metal metal, Cut cut) {
  for (auto s : t.runs)
    metal(s.L, s.t, s.a - LI[s.L].pad, s.b + LI[s.L].pad);
  bool sorted = searchByTrack(t.runs);
  auto covered = [&](int l, Via v) {
    return findOnTrack(t.runs, sorted, l, cross(l, v), [&](Seg s) { return coversLanding(s, l, v); }) >= 0;
  };
  for (auto v : t.cuts) {
    for (int l : {v.k - 1, v.k})
      if (l >= 0 && !covered(l, v)) {
        auto [lo, hi] = metalSpan(l, v);
        metal(l, cross(l, v), lo, hi);
      }
    cut(v);
  }
}
void indexTree(int id, const Tree &t, bool add) {
  indexExposed(id, t, add);
  visitTree(t, [&](int l, int tr, int lo, int hi) {
    if (add)
      OCC[l].add(tr, lo, hi, id);
    else
      OCC[l].del(tr, lo, hi, id);
  }, [&](Via v) {
    if (add)
      CUT[v.k].add(v.x, v.y, id);
    else
      CUT[v.k].del(v.x, v.y, id);
  });
}
} // namespace
void snapshotFixed() {
  // Save sorted fixed bins once. The old interval-by-interval replay
  // inserted before equal starts, reversing each such group. Reproduce
  // that order in the snapshot and restore each bin with one copy.
#pragma omp parallel for schedule(dynamic, 1) if (NETS.size() >= 256)
  for (int task = 0; task < NL * stripes; ++task) {
    int l = task / stripes, stripe = task % stripes;
    auto &out = snapshots[l][stripe];
    out.ends.clear();
    out.values.clear();
    out.cuts.clear();
    const auto &o = OCC[l];
    o.bins.visit(split(o.tn, stripe) * o.nb, split(o.tn, stripe + 1) * o.nb, [&](size_t ix, const auto &bin) {
      for (size_t i = 0; i < bin.size();) {
        size_t end = i + 1;
        while (end < bin.size() && bin[end].lo == bin[i].lo)
          ++end;
        for (size_t j = end; j > i;) {
          Iv iv = bin[--j];
          iv.net = fixedOwner(iv.net);
          out.values.push_back(iv);
        }
        i = end;
      }
      out.ends.emplace_back(ix, out.values.size());
    });
    const auto &g = CUT[l];
    int nc = cutStripes(l);
    if (stripe < nc) {
      auto edge = [&](int k) { return (size_t(g.nx) * k + nc - 1) / nc * g.ny; };
      g.cells.visit(edge(stripe), edge(stripe + 1), [&](size_t, const auto &bin) {
        for (auto c : bin) {
          c.net = fixedOwner(c.net);
          out.cuts.push_back(c);
        }
      });
    }
  }
}
void prepareBoard() {
  r2on = false;
  layouts.resize(NETS.size());
  versions.assign(NETS.size(), 0);
  struct Events {
    array<array<vector<FixedMetal>, stripes>, NL> metal;
    array<array<vector<CutRec>, stripes>, NL> cuts;
    vector<pair<int, Exposed>> exposed;
  };
  const int count = min<int>(omp_get_max_threads(), max<int>(1, NETS.size() / 2048));
  vector<Events> shards(count);
#pragma omp parallel for schedule(static) if(count > 1)
  for (int i = 0; i < count; ++i) {
    auto &events = shards[i];
    for (size_t id = NETS.size() * i / count; id < NETS.size() * (i + 1) / count; ++id) {
      const auto &n = NETS[id];
      auto &t = layouts[id];
      t.runs = mergeRuns(n.segs);
      t.cuts = n.vias;
      t.pins.clear();
      t.pins.reserve(n.terms.size());
      for (const auto &p : n.terms)
        t.pins.push_back(p.ioL < 0 && p.chosen >= 0 ? p.acc.at(p.chosen) : Cand{0, 0, -1});
      for (auto pad : exposedLandings(id, t))
        events.exposed.emplace_back(id, pad);
      visitTree(
          t,
          [&](int l, int tr, int lo, int hi) {
            events.metal[l][trackStripe(l, tr)].push_back({tr, {lo, hi, int(id)}});
          },
          [&](Via v) { events.cuts[v.k][cutStripe(v.k, v.x)].push_back({v.x, v.y, int(id)}); });
      for (auto h : n.haloIv)
        events.metal[h[0]][trackStripe(h[0], h[1])].push_back({h[1], {h[2], h[3], haloOwner(id)}});
    }
  }
#pragma omp parallel for schedule(dynamic, 1) if (count > 1)
  for (int task = 0; task < NL * stripes; ++task) {
    int l = task / stripes, piece = task % stripes;
    auto &o = OCC[l];
    auto &fixed = snapshots[l][piece];
    o.bins.visit(split(o.tn, piece) * o.nb, split(o.tn, piece + 1) * o.nb,
                 [&](size_t ix, const auto &) { o.bins.write(ix).clear(); });
    size_t start = 0;
    for (auto [ix, end] : fixed.ends) {
      o.bins.write(ix).assign(fixed.values.begin() + start, fixed.values.begin() + end);
      start = end;
    }
    for (const auto &shard : shards)
      for (auto [track, iv] : shard.metal[l][piece])
        o.add(track, iv.lo, iv.hi, iv.net, iv.physical);
    auto &g = CUT[l];
    g.cells.visit(split(g.cells.size(), piece), split(g.cells.size(), piece + 1),
                  [&](size_t ix, const auto &) { g.cells.write(ix).clear(); });
    auto &cross = g.crossingCuts;
    fill(cross.begin() + split(cross.size(), piece), cross.begin() + split(cross.size(), piece + 1), 0);
  }
  for (int color = 0; color < 2; ++color) {
#pragma omp parallel for schedule(dynamic, 1) if (count > 1)
    for (int task = 0; task < NL * (stripes / 2); ++task) {
      int l = task / (stripes / 2), piece = 2 * (task % (stripes / 2)) + color;
      if (piece >= cutStripes(l))
        continue;
      auto &g = CUT[l];
      for (auto c : snapshots[l][piece].cuts)
        g.add(c.x, c.y, c.net);
      for (const auto &shard : shards)
        for (auto c : shard.cuts[l][piece])
          g.add(c.x, c.y, c.net);
    }
  }
  for (const auto &events : shards)
    for (auto [id, pad] : events.exposed)
      addExposed(id, pad);
  cerr << "[board] ready for refinement\n";
}
bool movable(int id) {
  if (id < 0 || id >= int(NETS.size()))
    return false;
  const auto &n = NETS[id];
  if (n.crit || n.opens || !n.additionalAccess.empty() || n.terms.size() < 2 || n.terms.size() > 160)
    return false;
  for (const auto &p : n.terms)
    if (p.ioL < 0 && (p.chosen < 0 || p.acc.at(p.chosen).via == 2))
      return false;
  return true;
}
const Tree &View::tree(int id) const {
  if (auto i = candidate.find(id); i != candidate.end())
    return i->second;
  if (auto i = base.find(id); i != base.end())
    return i->second;
  return layouts.at(id);
}
void publish(const Patch &edits) {
  if (auto *changes = ClosureChanges::active) {
    ++changes->generation;
    for (const auto &[id, t] : edits) {
      changes->record(id, layouts[id]);
      changes->record(id, t);
    }
  }
  for (const auto &[id, t] : edits)
    indexTree(id, layouts[id], false);
  for (const auto &[id, t] : edits) {
    layouts[id] = t;
    indexTree(id, t, true);
    ++versions[id];
  }
}
void exportBoard() {
  for (int id = 0; id < int(NETS.size()); ++id)
    if (versions[id]) {
      auto &n = NETS[id];
      auto &t = layouts[id];
      n.segs = move(t.runs);
      n.vias = move(t.cuts);
      for (size_t u = 0; u < n.terms.size(); ++u)
        if (n.terms[u].ioL < 0 && n.terms[u].chosen >= 0)
          n.terms[u].acc.at(n.terms[u].chosen) = t.pins[u];
    }
}
vector<Iv> nearby(const View &v, int l, int track, int low, int high) {
  vector<Iv> found;
  allNearby(v, l, track, low, high, [&](Iv iv) {
    found.push_back(iv);
    return true;
  });
  return found;
}
} // namespace brx
