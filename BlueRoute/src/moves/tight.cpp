// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/moves.hpp"

namespace brx {
Patch tight(const Request &r) {
  // Tighten the tree to its first and last real contacts before the area
  // solver adds the minimum legal extension on each layer.
  Tree t = r.view.tree(r.id);
  auto reduced = shortcut(r.id, t, (r.hot ? 16 : 8) * LI[1].tp);
  if (!reduced.runs.empty() && cost(reduced).score() < cost(t).score())
    t = move(reduced);
  else if (!trim(t, r.id))
    return {};
  return {{r.id, move(t)}};
}
} // namespace brx
