// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/window_rules.hpp"

namespace brx {
vector<Tree> layouts;
vector<unsigned> versions;
namespace {
struct FixedMetal {
  int layer, track;
  Iv interval;
};
vector<FixedMetal> fixedMetal;
vector<pair<int, CutRec>> fixedCuts;
void indexTree(int id, const Tree &t, bool add) {
  indexExposed(id, t, add);
  for (auto s : t.runs) {
    auto &o = OCC[s.L];
    int lo = s.a - LI[s.L].pad, hi = s.b + LI[s.L].pad;
    if (add)
      o.add(s.t, lo, hi, id);
    else
      o.del(s.t, lo, hi, id);
  }
  for (auto v : t.cuts) {
    for (int l : {v.k - 1, v.k})
      if (l >= 0) {
        int tr = cross(l, v), a = along(l, v);
        bool covered = any_of(t.runs.begin(), t.runs.end(),
                              [&](Seg s) { return s.L == l && s.t == tr && contains(s, a); });
        if (!covered) {
          if (add)
            OCC[l].add(tr, a - LI[l].pad, a + LI[l].pad, id);
          else
            OCC[l].del(tr, a - LI[l].pad, a + LI[l].pad, id);
        }
      }
    if (add)
      CUT[v.k].add(v.x, v.y, id);
    else
      CUT[v.k].del(v.x, v.y, id);
  }
}
} // namespace
void snapshotFixed() {
  for (int l = 0; l < NL; ++l) {
    auto &o = OCC[l];
    for (int ti = 0; ti < o.tn; ++ti)
      for (int b = 0; b < o.nb; ++b)
        for (auto iv : o.bin(ti, b))
          if (o.bi(iv.lo) == b) {
            iv.net = fixedOwner(iv.net);
            fixedMetal.push_back({l, TRK[l][ti], iv});
          }
    for (auto &bucket : CUT[l].cells)
      for (auto c : bucket) {
        c.net = fixedOwner(c.net);
        fixedCuts.emplace_back(l, c);
      }
  }
}
void prepareBoard() {
  r2on = false;
  for (int l = 0; l < NL; ++l) {
    for (auto &b : OCC[l].bins)
      b.clear();
    for (auto &b : CUT[l].cells)
      b.clear();
  }
  for (auto f : fixedMetal)
    OCC[f.layer].add(f.track, f.interval.lo, f.interval.hi, f.interval.net);
  for (auto [k, c] : fixedCuts)
    CUT[k].add(c.x, c.y, c.net);
  layouts.resize(NETS.size());
  versions.assign(NETS.size(), 0);
  for (int id = 0; id < int(NETS.size()); ++id) {
    const auto &n = NETS[id];
    auto &t = layouts[id];
    t.runs = mergeRuns(n.segs);
    t.cuts = n.vias;
    for (const auto &p : n.terms)
      t.pins.push_back(p.ioL < 0 && p.chosen >= 0 ? p.acc.at(p.chosen) : Cand{0, 0, -1});
    indexTree(id, t, true);
    // Clock coupling reservations are obstacles to other nets throughout refinement.
    for (auto h : n.haloIv)
      OCC[h[0]].add(h[1], h[2], h[3], haloOwner(id));
  }
}
bool movable(int id) {
  if (id < 0 || id >= int(NETS.size()))
    return false;
  const auto &n = NETS[id];
  if (n.crit || n.opens || n.terms.size() < 2 || n.terms.size() > 160)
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
        if (n.terms[u].ioL < 0)
          n.terms[u].acc.at(n.terms[u].chosen) = t.pins[u];
    }
}
vector<Iv> nearby(const View &v, int l, int track, int low, int high) {
  vector<Iv> found;
  if (!onTrack(l, track))
    return found;
  const auto &o = OCC[l];
  int ti = trackIdx(l, track), first = o.bi(low);
  for (int b = first; b <= o.bi(high); ++b)
    for (auto iv : o.bin(ti, b)) {
      if (iv.lo > high)
        break;
      if (iv.hi >= low && (b == first || b == o.bi(iv.lo)) && !v.shadowed(iv.net))
        found.push_back(iv);
    }
  v.local([&](int id, const Tree &t) {
    for (auto s : t.runs)
      if (s.L == l && s.t == track) {
        int a = s.a - LI[l].pad, b = s.b + LI[l].pad;
        if (b >= low && a <= high)
          found.push_back({a, b, id});
      }
    // An edited tree shadows every old board entry for that owner, including
    // standalone via metal. Return those landings even if no run covers them.
    int pad = LI[l].pad;
    for (auto c : t.cuts) {
      if ((c.k != l && c.k != l + 1) || cross(l, c) != track)
        continue;
      int a = along(l, c);
      if (a + pad < low || a - pad > high)
        continue;
      if (none_of(t.runs.begin(), t.runs.end(),
                  [&](Seg s) { return s.L == l && s.t == track && contains(s, a); }))
        found.push_back({a - pad, a + pad, id});
    }
  });
  return found;
}
} // namespace brx
