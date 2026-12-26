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
  vector<Jog> jogs;
};
using Patch = map<int, Tree>;
struct Cost {
  long long wire = 0, vias = 0; // emitted centerline nm and cuts
  long long score() const { return wire + rule::viaCost * vias; }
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
// The metal intervals (layer, track, lo, hi) of a tree as the board holds them.
void treeMetal(const Tree &, const std::function<void(int, int, int, int)> &);
// Claim halos for NDR net id's metal (segs, vias, jogs): on its own track
// to the rule spacing, and on the tracks beside within the rule's reach,
// wherever no interval of any owner already covers the track. Other nets
// keep their default gap from a halo, so they keep the rule from the metal.
// board: from layouts[id], claimed for haloOwner(id) on the refinement board.
void claimNdrHalos(int id, bool board = false);
// In construction: drop net id's halos and claim them for its metal now.
void reclaimNdrHalos(int id);
// The pin-access tapers of every NDR net (ndrTapers), once access is known.
void prepareNdrTapers();
// Count (and with BRX_NDRDBG list) NDR metal outside the tapers that has
// another net's metal within the rule on its track or beside it.
int ndrAudit(const char *where, bool board = false, bool enforce = false);
void publish(const Patch &);
// Drop the elements of t whose emitted metal reaches no terminal; true
// when t had floating metal.
bool dropFloating(int id, Tree &t);
// One board edit of publish(): metal on a track or a cut. slot is the
// track index or the cut's column band; span is the last band its crossing
// neighborhood reaches.
struct BoardOp {
  bool cut, add;
  int layer, a, b, c, net; // metal: track, lo, hi; cut: x, y
  unsigned slot = 0, span = 0;
  bool found = false, present = false;
};
// The board edits publish(edits) makes, in its order.
void boardEdits(const Patch &, vector<BoardOp> &);
// publish() of each patch in order, split over a team of T threads: every
// thread calls phase 1, then after a barrier phase 2, with the same lists.
// ops[i] are the boardEdits of patches[i]; the trees move into the board.
void publishOwned(const vector<Patch *> &patches, const vector<vector<BoardOp> *> &ops, int phase, unsigned T,
                  unsigned me);
void exportBoard();
void repairEndcaps();

// The metal of a patch's trees per (net, layer, track), in the order
// allNearby reads a tree that is not canonical: its runs, then the jog pads
// no run covers, then the cut landings no run covers. For a caller that
// queries one unchanging patch many times: the patch must outlive it and
// not change while it is in use.
struct TreeTracks {
  explicit TreeTracks(const Patch &);
  // The intervals of net id on (layer, track), or {nullptr, nullptr}.
  pair<const Iv *, const Iv *> at(int id, int layer, int track) const {
    auto it = lower_bound(keys.begin(), keys.end(), array<int, 3>{id, layer, track},
                          [](const auto &k, const auto &q) { return k.first < q; });
    if (it == keys.end() || it->first != array<int, 3>{id, layer, track})
      return {nullptr, nullptr};
    return {ivs.data() + it->second.first, ivs.data() + it->second.second};
  }

private:
  vector<pair<array<int, 3>, pair<int, int>>> keys;
  vector<Iv> ivs;
};
// base is the private worker's accumulated edits since its last snapshot.
// candidate takes precedence over base, which takes precedence over the board.
struct View {
  const Patch &base;
  const Patch &candidate;
  // Set only during fitting of canonical candidates. Every cut is covered
  // by a run and the runs remain sorted by layer and track across extensions.
  bool canonicalCandidates = false;
  // When set (with canonicalCandidates false): TreeTracks(candidate), where
  // allNearby reads the candidate trees' metal.
  const TreeTracks *candidateTracks = nullptr;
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
