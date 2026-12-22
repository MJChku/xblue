// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/window_rules.hpp"
#include <cassert>

using namespace brx;
int main() {
  configureWindows({500,600},{30,60},2000);
  assert(boundarySide(5530+11,9,14) == -1);
  assert(!boundarySide(5530+11,9,14,true));
  assert(boundarySide(6260+11,9,14,true) == -1);
  configureWindows({570,570},{0,0}, 4000);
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
  configureWindows({570,570},{0,0},2000);
  Tree asymmetric;
  asymmetric.cuts = {{4,184208*KS,17916*KS,ViaForm::leftM6}};
  auto upper = exposedLandings(0,asymmetric);
  auto plate = [](Exposed p) { return p.layer == 3 && p.track == 17916 && p.low == 184181 && p.inward == 1; };
  assert(any_of(upper.begin(),upper.end(),plate));
  asymmetric.cuts.front().form = ViaForm::rightM6;
  upper = exposedLandings(0,asymmetric);
  assert(none_of(upper.begin(),upper.end(),plate));
  // BoomCore M5 Corner Spacing (seed 701, 16 threads): net38494 carries a
  // flush V5 at DEF (17916, 184208) whose M6 plate reaches x = 17950, the
  // left edge of the worker whose route box starts at 19950. DRT then sees
  // the bare M5 plate y = [184181, 184235] beside _126817_, whose M5 wire on
  // track 17964 ends at y = 184171: a 24 x 10 nm corner gap, below 40 nm.
  {
    DIEX = DIEY = 268336 * KS;
    auto tracks = [](int l, int first, int step, int lo, int hi) {
      TIX[l].assign(DIEX + 1, -1);
      TRK[l].clear();
      for (int v = first; v <= DIEX / KS; v += step)
        if (v >= lo && v <= hi) {
          TIX[l][v * KS] = int(TRK[l].size());
          TRK[l].push_back(v * KS);
        }
      LI[l].t0 = TRK[l].front();
      LI[l].tp = step * KS;
      LI[l].tn = int(TRK[l].size());
    };
    for (int l = 0; l < NL; ++l)
      tracks(l, l == 4 ? 16 : 12, l == 4 ? 64 : 48, l == 4 ? 183000 : 17000, l == 4 ? 185000 : 19000);
    for (int l = 0; l < NL; ++l) {
      OCC[l].init(l, DIEX);
      CUT[l].init(l);
    }
    auto run = [](int x, int y0, int y1) { // DEF centerline end points
      int pad = LI[3].pad - LI[3].ext;
      return Seg{3, x * KS, y0 * KS + pad, y1 * KS - pad};
    };
    Net victim{}, neighbor{};
    victim.segs = {run(17916, 184075, 184395)};
    victim.vias = {{4, 184208 * KS, 17916 * KS, ViaForm::leftM6}};
    neighbor.segs = {run(17964, 183789, 184159)};
    NETS = {victim, neighbor};
    prepareBoard();
    static const Patch none;
    View board{none, none};
    Witness corner{3, 17916, 184181, 1};
    assert(windowErrors(0, layouts[0], board).count(corner));
    // The neighbor sees the same witness through the exposed-pad index.
    assert(windowErrors(1, layouts[1], board).count(Witness{3, 17916, 184181, 0}));
    // Running the neighbor 1 nm into the plate's span makes it a parallel run.
    Tree longer = layouts[1];
    longer.runs[0].b = 184182 * KS - LI[3].pad;
    Patch grown{{1, longer}};
    View after{none, grown};
    assert(windowErrors(1, longer, after).empty());
    // The opposite flush form keeps the M6 plate inside the worker.
    Tree flipped = layouts[0];
    flipped.cuts[0].form = ViaForm::rightM6;
    assert(!windowErrors(0, flipped, board).count(corner));
  }
  cout << "Worker-boundary and via-pad regression passed\n";
}
