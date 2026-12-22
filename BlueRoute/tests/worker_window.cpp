// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/window_rules.hpp"
#include <cassert>

using namespace brx;
int main() {
  configureWindows(570, 4000);
  constexpr int edge = 7 * 570 + 10;
  // The wire and the via both intersect at exact edge contact.
  assert(!boundarySide(edge + 9, 9, 14));
  assert(boundarySide(edge + 11, 9, 14) == -1);
  assert(boundarySide(edge + 14, 9, 14) == -1);
  assert(!boundarySide(edge + 15, 9, 14));
  int row = (edge + 11) * KS;
  Tree t;
  t.pins = {{row, 400 * KS, 0}};
  t.cuts = {{0, row, 400 * KS}, {1, row, 436 * KS}};
  auto pads = exposedLandings(0, t);
  assert(pads.size() == 2);
  assert(pads[1].low - pads[0].high == 8);
  assert(!asap7::separatedEnds(8, 0));
  t.cuts.back().y = 418 * KS;
  assert(exposedLandings(0, t).size() == 1);
  cout << "Worker-boundary and via-pad regression passed\n";
}
