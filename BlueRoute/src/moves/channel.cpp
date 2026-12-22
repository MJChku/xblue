// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/moves.hpp"

namespace brx {
Patch channel(const Request &r) {
  auto a = anchor(r);
  auto s = r.view.tree(a.id).runs[a.index];
  int at = (s.a + s.b) / 2;
  vector<RunRef> triple{a};
  int direction = (r.pick & 1) ? 1 : -1;
  for (int i = 1; i < 3; ++i) {
    int tr = trackStep(s.L, s.t, i * direction);
    auto hits = inWindow(r, {s.L, tr, at, at}, 0, 0);
    if (hits.size() != 1 || any_of(triple.begin(), triple.end(), [&](auto b) { return b.id == hits[0].id; }))
      return {};
    triple.push_back(hits[0]);
  }
  vector<std::pair<RunRef, int>> shifts;
  for (int i = 0; i < 3; ++i)
    shifts.emplace_back(triple[i], r.view.tree(triple[(i + 1) % 3].id).runs[triple[(i + 1) % 3].index].t);
  return shiftSet(r, shifts);
}
} // namespace brx
