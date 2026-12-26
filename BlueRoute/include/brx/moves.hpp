// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/refinement.hpp"

namespace brx {
struct Request {
  View view;
  int id;
  unsigned pick;
  bool hot;
};
using Proposal = Patch (*)(const Request &);
class Move {
  Proposal propose;

public:
  const char *name;
  constexpr Move(const char *label, Proposal fn) : propose(fn), name(label) {}
  Patch attempt(const Request &r) const;
};
#define BRX_MOVES(X)                                                                                         \
  X(rebuild)                                                                                                 \
  X(branch) X(slide) X(transfer) X(fastExchange) X(exchange) X(cut) X(relayer) X(group) X(vacancy) X(box)    \
      X(repack) X(pair) X(strip) X(channel) X(tight) X(bundle) X(cycle)
#define DECLARE_MOVE(name) Patch name(const Request &);
BRX_MOVES(DECLARE_MOVE)
#undef DECLARE_MOVE
// A proposal sets this when the patch it returns is already the fixed point
// of legalize against r.view.base, so attempt() need not legalize it again.
void markLegal();
// The same net ids with identical ordered runs, ordered cuts (with via
// form) and pins.
bool samePatch(const Patch &, const Patch &);
// Threads of the exploring team that ran out of children and wait at its
// barrier, where they run tasks. A move spawns tasks only while some thread
// is idle; elsewhere it is 0.
extern std::atomic<int> idleExplorers;
struct RunRef {
  int id, index;
};
struct Rail {
  int layer, track, low, high;
};
bool shiftRun(Tree &, int id, int index, int target);
bool changeBranchLayer(Tree &, int id, int index, int targetLayer, int targetTrack);
bool changeLayer(Tree &, int id, int index, int targetLayer);
bool trim(Tree &, int);
int preferredTrack(const Tree &, int id, int index);
vector<RunRef> inWindow(const Request &, Rail, int across, int along);
Patch shiftSet(const Request &, const vector<std::pair<RunRef, int>> &);
vector<RunRef> otherRuns(const Request &, RunRef, int radius);
RunRef anchor(const Request &);
Patch assignTracks(const Request &, const vector<RunRef> &, vector<int>, bool);
Patch exchangeTracks(const Request &, RunRef, RunRef);
bool attachPin(Tree &, int, int, Cand);
bool detachPin(Tree &, int, int);
bool reroutePin(Tree &, int, int, unsigned);
Tree shortcut(int, const Tree &, int);
Tree buildTree(const Request &);
} // namespace brx
