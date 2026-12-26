// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/moves.hpp"

namespace brx {
Patch exchange(const Request &r) {
  auto a = anchor(r);
  Patch best;
  long long gain = r.hot ? -2 * rule::viaCost : 0;
  for (auto b : otherRuns(r, a, 4)) {
    auto p = exchangeTracks(r, a, b);
    if (p.empty() || !legalize(r.view.base, p))
      continue;
    long long saved = 0;
    for (auto &[id, t] : p)
      saved += cost(r.view.tree(id)).score() - cost(t).score();
    if (saved > gain) {
      gain = saved;
      best = move(p);
    }
  }
  if (!best.empty())
    markLegal();
  return best;
}
} // namespace brx
