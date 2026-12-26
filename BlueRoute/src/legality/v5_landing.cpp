// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/moves.hpp"
#include "brx/window_rules.hpp"

namespace brx {
// A default V5 cut inside a wider M6 top plate violates V5.M6.AUX.2.
// Try embedding its whole horizontal branch on M4 between the same M5
// trunks. Only the branch and its incident contacts may move.
void lowerV5Branches() {
  if (FLUSH < 0)
    return;
  for (int id = 0; id < int(layouts.size()); ++id) {
    const auto &tree = layouts[id];
    if (none_of(tree.cuts.begin(), tree.cuts.end(), [](Via c) { return c.k == FLUSH; }))
      continue;
    for (size_t j = 0; j < tree.runs.size();) {
      Seg s = tree.runs[j++];
      if (s.L != FLUSH)
        continue;
      int anchor = trackCeil(FLUSH - 2, s.t);
      for (int i = 0; i < 33; ++i) {
        int tr = trackStep(FLUSH - 2, anchor, i % 2 ? -(i + 1) / 2 : i / 2);
        if (!onTrack(FLUSH - 2, tr) || !OCC[FLUSH - 2].isFree(tr, s.a - LI[FLUSH - 2].pad, s.b + LI[FLUSH - 2].pad, id))
          continue;
        Patch p{{id, tree}};
        if (!changeBranchLayer(p.at(id), id, j - 1, FLUSH - 2, tr) || !legalLocalEdit(id, p, false))
          continue;
        publish(p);
        j = 0;
        break;
      }
    }
    moveInteriorV5s(id);
  }
}
} // namespace brx
