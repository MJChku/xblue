// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/moves.hpp"
#include "brx/commit_cells.hpp"
namespace brx {
#define INDEX(n) n##Index,
enum MoveIndex { BRX_MOVES(INDEX) countMoves };
#undef INDEX
extern const array<Move, countMoves> moves;
struct Stat {
  long long tried = 0, accepted = 0;
  Cost saved;
};
struct Step {
  int move;
  Cost saved;
};
// Axis-aligned footprint in internal coordinates.
struct Box {
  int x0 = INT_MAX, y0 = INT_MAX, x1 = INT_MIN, y1 = INT_MIN;
  void add(int x, int y) {
    x0 = min(x0, x);
    y0 = min(y0, y);
    x1 = max(x1, x);
    y1 = max(y1, y);
  }
  void add(const Box &b) {
    x0 = min(x0, b.x0);
    y0 = min(y0, b.y0);
    x1 = max(x1, b.x1);
    y1 = max(y1, b.y1);
  }
  bool empty() const { return x0 > x1; }
  bool meets(const Box &b) const { return !empty() && !b.empty() && x0 <= b.x1 && b.x0 <= x1 && y0 <= b.y1 && b.y0 <= y1; }
};
struct Child {
  Patch best;
  vector<Step> steps;
  array<int, countMoves> visits{};
  // Speculative crossover legalization against the batch snapshot. Valid when
  // no earlier sibling of the batch published inside the read footprint.
  Patch legal;
  bool legalOk = false;
  // best is exactly a patch that passed legalize against the board alone.
  bool bestLegal = false;
  Box reads, writes;
  // Sorted reach-sized grid cells holding the geometry of reads and writes.
  vector<size_t> cells;
  // Board edits that publishing best makes, kept current by speculate and settle.
  vector<BoardOp> ops;
  // Cells of best that settle's legalize moved outside cells; settle then
  // rejects the child.
  vector<size_t> escaped;
};
enum class Phase { buildTrees, straighten, walk, polish };
unsigned mix(unsigned);
Child explore(int, unsigned, Phase, int);
void speculate(Child &);
Box treeBox(const Tree &);
struct CrossTimes {
  double settle = 0, publish = 0;
  long fallbacks = 0, levels = 0;
  // Children settle rejected because their geometry left their cells.
  long escapes = 0;
};
extern CrossTimes crossTimes;
bool settle(Child &, bool fresh);
void commit(const Child &, array<Stat, countMoves> &, vector<unsigned> &, unsigned);
} // namespace brx
