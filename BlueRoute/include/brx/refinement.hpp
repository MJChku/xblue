// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/occupancy.hpp"

namespace brx {
// Runs use the constructor's track, padded core interval representation.
// A Tree owns the selected access for each terminal as well as its conductors.
struct Tree {
  vector<Seg> runs;
  vector<Via> cuts;
  vector<Cand> pins;
};
using Patch = map<int, Tree>;
struct Cost {
  long long wire = 0, vias = 0; // emitted centerline nm and cuts
  long long score() const { return wire + 80 * vias; }
};
inline Cost operator-(Cost a, Cost b) { return {a.wire - b.wire, a.vias - b.vias}; }
inline Cost operator+(Cost a, Cost b) { return {a.wire + b.wire, a.vias + b.vias}; }
inline auto key(const Seg &s) { return tie(s.L, s.t, s.a, s.b); }
inline auto key(const Via &v) { return tie(v.k, v.x, v.y); }
inline bool same(Cand a, Cand b) { return a.x == b.x && a.y == b.y && a.via == b.via; }
inline int cross(int l, Via v) { return LI[l].vert ? v.x : v.y; }
inline int along(int l, Via v) { return LI[l].vert ? v.y : v.x; }
inline Via crossing(int cut, int l, int t, int a) { return {cut, LI[l].vert ? t : a, LI[l].vert ? a : t}; }
inline bool contains(Seg s, int a) { return s.a <= a && a <= s.b; }
vector<Seg> mergeRuns(vector<Seg>);
void canonical(Tree &);
Cost cost(const Tree &);
bool movable(int);
extern vector<Tree> layouts;
extern vector<unsigned> versions;
void prepareBoard();
void publish(const Patch &);
void exportBoard();
void repairEndcaps();

// base is the private worker's accumulated edits since its last snapshot.
// candidate takes precedence over base, which takes precedence over the board.
struct View {
  const Patch &base;
  const Patch &candidate;
  // Set only during fitting of canonical candidates. Every cut is covered
  // by a run and the runs remain sorted by layer and track across extensions.
  bool canonicalCandidates = false;
  const Tree &tree(int) const;
  bool shadowed(int id) const { return base.count(id) || candidate.count(id); }
  template <class F> void local(F f) const {
    for (const auto &[id, t] : base)
      if (!candidate.count(id))
        f(id, t);
    for (const auto &[id, t] : candidate)
      f(id, t);
  }
};
vector<Iv> nearby(const View &, int layer, int track, int low, int high);
bool legalize(const Patch &base, Patch &edits, bool closure = false);
bool connected(int, const Tree &);
bool supportsPrivateLandings(const Net &, const vector<Seg> &);
constexpr int fixedOwner(int id) { return id < 0 ? -2 : -3 - id; }
constexpr int haloOwner(int id) { return INT_MIN + id; }
constexpr bool isHalo(int tag) { return tag < INT_MIN / 2; }
void snapshotFixed();
} // namespace brx
