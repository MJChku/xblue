// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/moves.hpp"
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
struct Child {
  Patch best;
  vector<Step> steps;
  array<int, countMoves> visits{};
};
enum class Phase { buildTrees, straighten, walk, polish };
unsigned mix(unsigned);
Child explore(int, unsigned, Phase, int);
bool crossChild(Child &, array<Stat, countMoves> &, vector<unsigned> &, unsigned);
} // namespace brx
