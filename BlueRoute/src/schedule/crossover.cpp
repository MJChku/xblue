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
namespace {
void rasterize(vector<size_t> &out, const Tree &t) {
  const auto grid = CellGrid::die();
  auto cell = [&](int x, int y) { return grid.at(x, y); };
  for (auto s : t.runs) {
    int lo = s.a - LI[s.L].pad, hi = s.b + LI[s.L].pad;
    for (int a = lo;; a = min(hi, (a / reachCell + 1) * reachCell)) {
      out.push_back(LI[s.L].vert ? cell(s.t, a) : cell(a, s.t));
      if (a >= hi)
        break;
    }
  }
  for (auto v : t.cuts)
    out.push_back(cell(v.x, v.y));
  for (auto p : t.pins)
    if (p.x || p.y)
      out.push_back(cell(p.x, p.y));
}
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
  // legalize is idempotent on its own result over the same view.
  static const bool verify = getenv("BRX_VERIFY_LEGAL") != nullptr;
  if (c.bestLegal && !verify)
    c.legalOk = true;
  else {
    c.legalOk = legalize({}, c.legal);
    if (c.bestLegal && !(c.legalOk && samePatch(c.legal, c.best))) {
      cerr << "[verify] speculate: best is not a legalize fixed point\n";
      abort();
    }
  }
  for (const auto &[id, t] : c.legal)
    footprint(own, t);
  c.ops.clear();
  if (c.legalOk)
    boardEdits(c.legal, c.ops);
  c.cells.clear();
  for (const auto &[id, t] : c.best) {
    rasterize(c.cells, t);
    rasterize(c.cells, layouts[id]);
  }
  for (const auto &[id, t] : c.legal)
    rasterize(c.cells, t);
  sort(c.cells.begin(), c.cells.end());
  c.cells.erase(unique(c.cells.begin(), c.cells.end()), c.cells.end());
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
  } else {
    if (!legalize({}, c.best))
      return false;
    c.ops.clear();
    boardEdits(c.best, c.ops);
    // Dependencies were taken from the cells of the incumbent and the
    // speculative trees. A sibling outside them may have read or may read
    // the area this result reaches, so the result is not the serial one:
    // reject it. Legalize starts from best, whose cells are included, and
    // removes or extends geometry, so what it read lies within reach of
    // best or of the result.
    vector<size_t> now;
    for (const auto &[id, t] : c.best)
      rasterize(now, t);
    sort(now.begin(), now.end());
    now.erase(unique(now.begin(), now.end()), now.end());
    c.escaped.clear();
    set_difference(now.begin(), now.end(), c.cells.begin(), c.cells.end(), back_inserter(c.escaped));
    if (!c.escaped.empty())
      return false;
  }
  for (const auto &[id, t] : c.best)
    actual = actual + (cost(layouts[id]) - cost(t));
  return actual.wire == expected.wire && actual.vias == expected.vias;
}
void commit(const Child &c, array<Stat, countMoves> &stats, vector<unsigned> &stamps, unsigned epoch) {
  // Crossover unions compatible worker layouts at whole transaction
  // boundaries, including any donors that paid for a receiver. The caller
  // publishes c.best.
  for (const auto &[id, t] : c.best)
    stamps[id] = epoch;
  for (auto step : c.steps) {
    auto &s = stats[step.move];
    ++s.accepted;
    s.saved = s.saved + step.saved;
  }
}
} // namespace brx
