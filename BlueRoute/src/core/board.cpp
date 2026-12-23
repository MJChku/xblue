// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/window_rules.hpp"
#include "brx/nearby.hpp"

namespace brx {
vector<Tree> layouts;
vector<unsigned> versions;
namespace {
struct FixedMetal {
  int track;
  Iv interval;
};
array<vector<FixedMetal>, NL> fixedMetal;
array<vector<CutRec>, NL> fixedCuts;

template <class Metal, class Cut>
void visitTree(const Tree &t, Metal metal, Cut cut) {
  for (auto s : t.runs)
    metal(s.L, s.t, s.a - LI[s.L].pad, s.b + LI[s.L].pad);
  for (auto v : t.cuts) {
    for (int l : {v.k - 1, v.k})
      if (l >= 0 && none_of(t.runs.begin(), t.runs.end(), [&](Seg s) { return coversLanding(s, l, v); })) {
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
  // Scan contiguous track and bucket ranges in parallel, then concatenate
  // them in order: the same sequence as one scan per layer.
  constexpr int pieces = 64;
  struct Piece {
    vector<FixedMetal> metal;
    vector<CutRec> cuts;
  };
  vector<Piece> parts(NL * pieces);
#pragma omp parallel for schedule(dynamic, 1) if(NETS.size() >= 256)
  for (int task = 0; task < NL * pieces; ++task) {
    int l = task / pieces, piece = task % pieces;
    auto &o = OCC[l];
    auto &out = parts[task];
    for (int ti = int(1LL * o.tn * piece / pieces); ti < int(1LL * o.tn * (piece + 1) / pieces); ++ti)
      for (int b = 0; b < o.nb; ++b)
        for (auto iv : o.bin(ti, b))
          if (o.bi(iv.lo) == b) {
            iv.net = fixedOwner(iv.net);
            out.metal.push_back({TRK[l][ti], iv});
          }
    const auto &cells = CUT[l].cells;
    for (size_t i = cells.size() * piece / pieces; i < cells.size() * (piece + 1) / pieces; ++i)
      for (auto c : cells[i]) {
        c.net = fixedOwner(c.net);
        out.cuts.push_back(c);
      }
  }
#pragma omp parallel for schedule(dynamic, 1) if(NETS.size() >= 256)
  for (int l = 0; l < NL; ++l) {
    size_t metal = fixedMetal[l].size(), cuts = fixedCuts[l].size();
    for (int piece = 0; piece < pieces; ++piece) {
      metal += parts[l * pieces + piece].metal.size();
      cuts += parts[l * pieces + piece].cuts.size();
    }
    fixedMetal[l].reserve(metal);
    fixedCuts[l].reserve(cuts);
    for (int piece = 0; piece < pieces; ++piece) {
      auto &part = parts[l * pieces + piece];
      fixedMetal[l].insert(fixedMetal[l].end(), part.metal.begin(), part.metal.end());
      fixedCuts[l].insert(fixedCuts[l].end(), part.cuts.begin(), part.cuts.end());
      part = {};
    }
  }
}
void prepareBoard() {
  r2on = false;
  layouts.resize(NETS.size());
  versions.assign(NETS.size(), 0);
  struct Events {
    array<vector<FixedMetal>, NL> metal;
    array<vector<CutRec>, NL> cuts;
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
      t.pins.reserve(n.terms.size());
      for (const auto &p : n.terms)
        t.pins.push_back(p.ioL < 0 && p.chosen >= 0 ? p.acc.at(p.chosen) : Cand{0, 0, -1});
      for (auto pad : exposedLandings(id, t))
        events.exposed.emplace_back(id, pad);
      visitTree(t, [&](int l, int tr, int lo, int hi) {
        events.metal[l].push_back({tr, {lo, hi, int(id)}});
      }, [&](Via v) {
        events.cuts[v.k].push_back({v.x, v.y, int(id)});
      });
      for (auto h : n.haloIv)
        events.metal[h[0]].push_back({h[1], {h[2], h[3], haloOwner(id)}});
    }
  }
  // Replay each independent layer in the same fixed-then-net order as
  // serial insertion. Equal-start intervals and coincident cuts keep their
  // exact prior order, including the clock coupling reservations.
#pragma omp parallel for schedule(dynamic, 1) if(count > 1)
  for (int l = 0; l < NL; ++l) {
    auto &o = OCC[l];
    for (auto &bin : o.bins)
      bin.clear();
    CUT[l].clearCuts();
    auto install = [&](const vector<FixedMetal> &metal, const vector<CutRec> &cuts) {
      for (auto [track, iv] : metal)
        o.add(track, iv.lo, iv.hi, iv.net, iv.physical);
      for (auto c : cuts)
        CUT[l].add(c.x, c.y, c.net);
    };
    install(fixedMetal[l], fixedCuts[l]);
    for (const auto &events : shards)
      install(events.metal[l], events.cuts[l]);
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
