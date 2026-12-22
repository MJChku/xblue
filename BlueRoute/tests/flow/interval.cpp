// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/interval_bridge.hpp"
#include "brx/occupancy.hpp"
#include <cassert>
int main() {
  DIEX = DIEY = 2000 * KS;
  for (int l = 0; l < NL; ++l) {
    LI[l].tp = asap7::pitchNm[l] * KS;
    TIX[l].assign(DIEX + 1, -1);
    for (int t = LI[l].tp / 4; t < DIEX; t += LI[l].tp) {
      TIX[l][t] = TRK[l].size();
      TRK[l].push_back(t);
    }
    LI[l].tn = TRK[l].size();
    OCC[l].init(l, DIEX);
    CUT[l].init(l);
  }
  int first = TRK[0][6], second = TRK[0][12], trap = TRK[0][1];
  OCC[0].add(trap, 0, DIEY, 9);
  int a = TRK[1][8], b = TRK[1][14];
  vector<Anchor> left{{0, 0, trap, a, {trap, a, 2}}, {0, 0, first, a, {first, a, 2}}};
  vector<Anchor> right{{-1, 0, second, b, {0, 0, -1}}};
  JoiningPath path;
  assert(!intervalBridge(2, 0, left, right, path));
  assert(intervalBridge(2, 1, left, right, path));
  assert(!intervalBridge(2, 1, left, right, path, {}, 0));
  assert(!intervalBridge(2, 1, left, right, path, {}, SIZE_MAX, [](Seg) { return false; }));
  // Force both wavefronts to cross at a particular M3 column.
  int crossing = TRK[1][11];
  auto prefix = [&](Seg s) { return s.L != 0 || s.a == crossing || s.b == crossing; };
  assert(intervalBridge(2, 1, left, right, path, {}, SIZE_MAX, prefix));
  for (auto c : path.cuts)
    assert(c.y == crossing);
  unsigned meets = 0;
  assert(intervalBridge(2, 1, left, right, path, [&](JoiningPath &) { return ++meets > 1; }));
  assert(meets == 2);
  assert(path.from.track == first && path.to.terminal == -1);
  assert(path.cuts.size() >= 2);
  for (auto v : path.cuts)
    assert(CUT[v.k].check(v.x, v.y, 9) == 0); // search is side-effect free
  for (auto s : path.runs)
    assert(OCC[s.L].isFree(s.t, s.a - LI[s.L].pad, s.b + LI[s.L].pad, 2));
}
