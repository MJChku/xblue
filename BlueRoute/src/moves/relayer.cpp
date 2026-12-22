// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/moves.hpp"

namespace brx {
Patch relayer(const Request &r) {
  auto &old = r.view.tree(r.id);
  for (int j = 0; j < int(old.runs.size()); ++j) {
    int i = (r.pick + j) % old.runs.size();
    for (int step : {-2, 2}) {
      Tree t = old;
      if (changeLayer(t, r.id, i, old.runs[i].L + step))
        return {{r.id, move(t)}};
    }
  }
  return {};
}
} // namespace brx
