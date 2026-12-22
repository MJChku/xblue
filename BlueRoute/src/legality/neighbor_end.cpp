// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/polygon_fit.hpp"

namespace brx {
// A boundary-visible via can be immutable while the facing end on the
// inward track has free metal. Change only that end or its incident trunk.
bool moveFacingEnd(int id, Witness w) {
  int owner = w.neighbor;
  if (owner < 0 || owner >= int(layouts.size()))
    return false;
  static const Patch empty;
  auto &tree = layouts[owner];
  int radius = 2 * (asap7::minLengthNm[w.layer] + asap7::gapNm[w.layer]) * KS;
  Via pos = crossing(0, w.layer, w.track * KS, w.along * KS);
  auto commit = [&](Tree trial) {
    Patch p{{owner, move(trial)}};
    if (!legalLocalEdit(owner, p, false))
      return false;
    View board{empty, p};
    const auto &focus = board.tree(id);
    if (windowErrors(id, focus, board).count(w) || physicalErrors(id, focus, board).count(w))
      return false;
    publish(p);
    return true;
  };
  for (int j = 0; j < int(tree.runs.size()); ++j) {
    auto s = tree.runs[j];
    if (abs(s.L - w.layer) > 1 || abs(s.t - cross(s.L, pos)) > radius || along(s.L, pos) < s.a - radius ||
        along(s.L, pos) > s.b + radius)
      continue;
    if (s.L == w.layer) {
      for (int d = 1; d * KS <= radius; ++d)
        for (int sign : {1, -1})
          for (bool low : {false, true}) {
            int edge = low ? s.a - LI[s.L].pad : s.b + LI[s.L].pad;
            if (abs(edge - w.along * KS) > radius)
              continue;
            Tree trial = tree;
            auto &changed = trial.runs[j];
            (low ? changed.a : changed.b) += d * sign * KS;
            if (changed.a <= changed.b && commit(move(trial)))
              return true;
          }
    }
    for (int steps = 1; steps <= 8; ++steps)
      for (int sign : {-1, 1}) {
        Tree trial = tree;
        if (translateTrunk(owner, trial, j, trackStep(s.L, s.t, sign * steps)) && commit(move(trial)))
          return true;
      }
  }
  return false;
}
} // namespace brx
