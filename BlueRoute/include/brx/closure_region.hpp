// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/refinement.hpp"

namespace brx {
// Bounds include routed metal and the private cuts inspected by windowErrors.
struct ClosureBox {
  int x0 = INT_MAX, y0 = INT_MAX, x1 = INT_MIN, y1 = INT_MIN;
  void point(int x, int y) {
    x0 = min(x0, x);
    x1 = max(x1, x);
    y0 = min(y0, y);
    y1 = max(y1, y);
  }
  ClosureBox() = default;
  ClosureBox(int id, const Tree &t) {
    for (auto s : t.runs) {
      auto first = crossing(0, s.L, s.t, s.a), last = crossing(0, s.L, s.t, s.b);
      point(first.x, first.y);
      point(last.x, last.y);
    }
    for (auto v : t.cuts)
      point(v.x, v.y);
    for (auto v : NETS[id].leadCuts)
      point(v.x, v.y);
  }
};
// Generation per spatial cell while closure is publishing sequentially.
// A cached query is valid until an old or new shape in its neighborhood
// changes, or until the tree itself is replaced.
class ClosureChanges {
  static constexpr int shift = 13;
  int ny = (DIEY >> shift) + 1;
  vector<unsigned> stamp;
  template <class F> bool cells(const ClosureBox &b, int pad, F visit) const {
    if (b.x0 > b.x1)
      return false;
    for (int x = max(0, b.x0 - pad) >> shift; x <= min(DIEX, b.x1 + pad) >> shift; ++x)
      for (int y = max(0, b.y0 - pad) >> shift; y <= min(DIEY, b.y1 + pad) >> shift; ++y)
        if (visit(size_t(x) * ny + y))
          return true;
    return false;
  }

public:
  unsigned generation = 0;
  static inline ClosureChanges *active = nullptr;
  ClosureChanges() : stamp(size_t((DIEX >> shift) + 1) * ny) { active = this; }
  ~ClosureChanges() { active = nullptr; }
  void record(int id, const Tree &t) {
    cells(ClosureBox(id, t), 0, [&](size_t i) {
      stamp[i] = generation;
      return false;
    });
  }
  bool stale(const ClosureBox &b, unsigned since) const {
    if (since == generation)
      return false;
    // Covers a neighbor pitch, both via plates, a min-area extension and
    // the 80 nm M6 end query. Coordinates are eighths of a nanometre.
    return cells(b, 256 * KS, [&](size_t i) { return stamp[i] > since; });
  }
};
} // namespace brx
