// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/moves.hpp"

namespace brx {
// Replace one crossing by a three-cut jog on its original pair of layers.
// Leave the far ends and every other branch of the tree fixed.
bool jogCut(Tree &t, int cut, int layer, int crossStep, int backStep) {
  Via old = t.cuts.at(cut);
  if (!old.k || (layer != old.k && layer != old.k - 1))
    return false;
  int adj = layer == old.k ? layer - 1 : layer + 1;
  int tr = cross(layer, old), a = along(layer, old);
  int newA = trackStep(adj, a, crossStep), newT = trackStep(layer, tr, backStep);
  if (!onTrack(adj, newA) || !onTrack(layer, newT))
    return false;
  auto index = [&](int l) {
    auto it = find_if(t.runs.begin(), t.runs.end(),
                      [&](Seg s) { return s.L == l && s.t == cross(l, old) && contains(s, along(l, old)); });
    return int(it - t.runs.begin());
  };
  int i = index(layer), j = index(adj);
  if (i == int(t.runs.size()) || j == int(t.runs.size()))
    return false;
  auto extend = [](Seg &s, int p) {
    s.a = min(s.a, p);
    s.b = max(s.b, p);
  };
  extend(t.runs[i], newA);
  extend(t.runs[j], newT);
  t.cuts[cut] = crossing(old.k, layer, tr, newA);
  t.cuts.push_back(crossing(old.k, layer, newT, newA));
  t.cuts.push_back(crossing(old.k, layer, newT, a));
  t.runs.push_back({adj, newA, min(tr, newT), max(tr, newT)});
  t.runs.push_back({layer, newT, min(a, newA), max(a, newA)});
  return true;
}
} // namespace brx
