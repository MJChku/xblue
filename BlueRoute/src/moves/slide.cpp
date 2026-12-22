// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/moves.hpp"

namespace brx {
Patch slide(const Request &r) {
  const auto &t = r.view.tree(r.id);
  Patch best;
  long long price = cost(t).score();
  for (int j = 0; j < int(t.runs.size()); ++j) {
    int i = (j + r.pick) % t.runs.size();
    auto s = t.runs[i];
    int target = preferredTrack(t, r.id, i);
    if (target == s.t || !onTrack(s.L, target))
      continue;
    int step = target > s.t ? -1 : 1;
    for (int k = 0; k < 6 && target != s.t; ++k, target = trackStep(s.L, target, step)) {
      if (!OCC[s.L].isFree(target, s.a - LI[s.L].pad, s.b + LI[s.L].pad, r.id))
        continue;
      auto p = shiftSet(r, {{{r.id, i}, target}});
      if (p.empty())
        break;
      if (cost(p.begin()->second).score() < price && legalize(r.view.base, p)) {
        auto c = cost(p.begin()->second).score();
        if (c < price) {
          price = c;
          best = move(p);
        }
        break;
      }
    }
  }
  return best;
}
} // namespace brx
