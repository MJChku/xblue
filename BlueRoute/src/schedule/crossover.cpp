// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/worker.hpp"
namespace brx {
bool crossChild(Child &c, array<Stat, countMoves> &stats, vector<unsigned> &stamps, unsigned epoch) {
  for (size_t i = 0; i < countMoves; ++i)
    stats[i].tried += c.visits[i];
  if (c.best.empty())
    return false;
  bool stale = false;
  Cost expected, actual;
  for (auto step : c.steps)
    expected = expected + step.saved;
  for (const auto &[id, t] : c.best)
    stale |= stamps[id] == epoch;
  if (stale || !legalize({}, c.best))
    return false;
  for (const auto &[id, t] : c.best)
    actual = actual + (cost(layouts[id]) - cost(t));
  if (actual.wire != expected.wire || actual.vias != expected.vias)
    return false;
  // Crossover unions compatible worker layouts at whole transaction
  // boundaries, including any donors that paid for a receiver.
  publish(c.best);
  for (const auto &[id, t] : c.best)
    stamps[id] = epoch;
  for (auto step : c.steps) {
    auto &s = stats[step.move];
    ++s.accepted;
    s.saved = s.saved + step.saved;
  }
  return true;
}
} // namespace brx
