// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "../technology.hpp"
#include "brx/interval_bridge.hpp"
#include "brx/occupancy.hpp"
#include <cassert>
// An empty board of side `die` DBU with tracks a quarter pitch off the origin.
void board(int die) {
  DIEX = DIEY = die * KS;
  for (int l = 0; l < NL; ++l) {
    TRK[l].clear();
    LI[l].tp = rule::pitch[l] * KS;
    TIX[l].assign(DIEX + 1, -1);
    for (int t = LI[l].tp / 4; t < DIEX; t += LI[l].tp) {
      TIX[l][t] = TRK[l].size();
      TRK[l].push_back(t);
    }
    LI[l].tn = TRK[l].size();
    OCC[l].init(l, DIEX);
    CUT[l].init(l);
  }
}
int main() {
  loadTechnology();
  board(2000);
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
  // A net's last-resort joins share one step budget. The join from an opened
  // escape that cannot meet its target stops at its own crossing quota and
  // leaves the budget to the next opened escape.
  board(40000);
  NETS.assign(3, Net{});
  NETS[2].terms.resize(2);
  // A wall across every layer at the middle of the die (x for layers whose
  // tracks run along y, the track coordinate otherwise) splits it in two.
  const int mid = DIEX / 2;
  for (int l = 0; l < NL; ++l)
    for (int t : TRK[l])
      if (!LI[l].vert)
        OCC[l].add(t, mid - 2 * LI[l].tp, mid + 2 * LI[l].tp, 9);
      else if (abs(t - mid) <= 2 * LI[l].tp)
        OCC[l].add(t, 0, DIEY, 9);
  // A layer-0 site: a layer-0 track index and a layer-1 column index.
  auto site = [](int track, int column) { return Anchor{-1, 0, TRK[0][track], TRK[1][column], {0, 0, -1}}; };
  // Beyond the wall: the far column if layer-0 tracks cross it, else the far track.
  bool crossing0 = !LI[0].vert;
  Anchor opened = site(100, 100), near = site(108, 104),
         beyond = crossing0 ? site(100, int(TRK[1].size()) - 100) : site(int(TRK[0].size()) - 100, 100);
  bridgeSteps = 0;
  bridgeCap = 1 << 16;
  JoiningPath joined;
  assert(!joinOpenedEscape(2, opened, {beyond}, joined, {}, {}));
  assert(!bridgeSpent());
  assert(joinOpenedEscape(2, opened, {near}, joined, {}, {}));
  bridgeCap = SIZE_MAX;
}
