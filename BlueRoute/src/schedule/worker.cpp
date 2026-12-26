// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/worker.hpp"
namespace brx {
#define REGISTER(n) Move{#n, n},
const array<Move, countMoves> moves = {BRX_MOVES(REGISTER)};
#undef REGISTER
unsigned mix(unsigned v) {
  v ^= v >> 16;
  v *= 0x7feb352dU;
  v ^= v >> 15;
  v *= 0x846ca68bU;
  return v ^ (v >> 16);
}
Child explore(int id, unsigned seed, Phase phase, int ordinal) {
  static const Patch empty;
  Patch local;
  Child child;
  vector<Step> history;
  long long saving = 0, peak = 0;
  const bool walk = phase == Phase::walk;
  long long cap = walk ? max<long long>(rule::viaCost, min<long long>(cost(layouts[id]).score() / 32, 6 * rule::viaCost)) : 0;
  int steps = walk ? 6 : (phase == Phase::polish ? 3 : 1);
  for (int i = 0; i < steps; ++i) {
    seed = mix(seed + i + 1);
    int m = 0;
    switch (phase) {
    case Phase::buildTrees:
      m = rebuildIndex;
      break;
    case Phase::straighten:
      m = tightIndex;
      break;
    case Phase::walk:
      m = i == 0 ? ordinal % countMoves : seed % countMoves;
      break;
    case Phase::polish:
      m = i == 0 ? (ordinal % 3 == 0 ? rebuildIndex : transferIndex) : (i == 1 ? slideIndex : tightIndex);
      break;
    }
    bool hot = walk && i < 3;
    // Cool from the far point by retrying topology, then compacting the
    // same trees. The best prefix may include intermediate uphill moves.
    if (walk && !hot)
      m = i == 3 ? transferIndex : (i == 4 ? slideIndex : tightIndex);
    int target = id;
    if (!local.empty() && i % 2) {
      auto it = local.begin();
      advance(it, seed % local.size());
      target = it->first;
    }
    Request r{{local, empty}, target, seed, hot};
    ++child.visits[m];
    auto edits = moves[m].attempt(r);
    if (edits.empty())
      continue;
    Cost gain;
    for (const auto &[net, t] : edits)
      gain = gain + (cost(r.view.tree(net)) - cost(t));
    if ((!hot && gain.score() <= 0) || peak - saving - gain.score() > cap)
      continue;
    // The step legalized edits over local; when edits shadow all of local,
    // that is the board-only view speculate() would use.
    bool whole = all_of(local.begin(), local.end(), [&](const auto &e) { return edits.count(e.first) > 0; });
    for (auto &[net, t] : edits)
      local[net] = move(t);
    history.push_back({m, gain});
    saving += gain.score();
    if (saving > peak) {
      peak = saving;
      child.best = local;
      child.bestLegal = whole;
      child.steps = history;
    }
  }
  return child;
}
} // namespace brx
