// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/worker.hpp"
namespace brx {
namespace {
void footprint(Box &b, const Tree &t) {
  for (auto s : t.runs) {
    int lo = s.a - LI[s.L].pad, hi = s.b + LI[s.L].pad;
    if (LI[s.L].vert) {
      b.add(s.t, lo);
      b.add(s.t, hi);
    } else {
      b.add(lo, s.t);
      b.add(hi, s.t);
    }
  }
  for (auto v : t.cuts)
    b.add(v.x, v.y);
  for (auto p : t.pins)
    if (p.x || p.y)
      b.add(p.x, p.y);
}
// Every rule check reads geometry within a few pitches of the edited trees;
// one micron is an order of magnitude past the widest window.
constexpr int reach = 1000 * KS;
} // namespace
CrossTimes crossTimes;
Box treeBox(const Tree &t) {
  Box b;
  footprint(b, t);
  return b;
}
void speculate(Child &c) {
  if (c.best.empty())
    return;
  Box own;
  for (const auto &[id, t] : c.best) {
    footprint(own, t);
    footprint(own, layouts[id]);
  }
  c.legal = c.best;
  c.legalOk = legalize({}, c.legal);
  for (const auto &[id, t] : c.legal)
    footprint(own, t);
  c.writes = own;
  c.reads = own;
  c.reads.x0 -= reach;
  c.reads.y0 -= reach;
  c.reads.x1 += reach;
  c.reads.y1 += reach;
}
bool settle(Child &c, bool fresh) {
  Cost expected, actual;
  for (auto step : c.steps)
    expected = expected + step.saved;
  if (fresh) {
    if (!c.legalOk)
      return false;
    c.best = move(c.legal);
  } else if (!legalize({}, c.best))
    return false;
  for (const auto &[id, t] : c.best)
    actual = actual + (cost(layouts[id]) - cost(t));
  return actual.wire == expected.wire && actual.vias == expected.vias;
}
void commit(const Child &c, array<Stat, countMoves> &stats, vector<unsigned> &stamps, unsigned epoch) {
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
}
} // namespace brx
