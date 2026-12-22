// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/moves.hpp"

namespace brx {
Patch transfer(const Request &r) {
  auto t = r.view.tree(r.id);
  int u = r.pick % t.pins.size();
  if (!reroutePin(t, r.id, u, r.pick / 7))
    return {};
  return {{r.id, move(t)}};
}
} // namespace brx
