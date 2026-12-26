// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "technology.hpp"
#include "brx/window_rules.hpp"
#include "brx/physical.hpp"
#include <cassert>

using namespace brx;
int main() {
  loadTechnology();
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
  assert(!rule::separatedEnds(8, 0));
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
  // leon3_vta_noc, 32 refinement chains: _077288_ has a V2 at DEF
  // (304929, 951597) whose M2 pad [304915, 304943] is worker-exposed with
  // inward track 951633. There the FAx1 B pin of _084074_ is fixed M2 metal
  // starting at x = 304943, and its own M2 run lies on that pin. Here both
  // axes are shifted by multiples of the 3990 nm worker and the 36 nm pitch.
  // DRT unites the pin and the run, so only the ends of the union are
  // corners. Running the neighbour run 1 nm past the pad removes the corner
  // even though the fixed pin interval alone still ends at 304943.
  {
    configureWindows({570, 570}, {0, 0}, 2000);
    DIEX = DIEY = 40000 * KS;
    for (int l = 0; l < NL; ++l) {
      TIX[l].assign(DIEX + 1, -1);
      TRK[l].clear();
      for (int v = 9; v <= DIEX / KS; v += 36) {
        TIX[l][v * KS] = int(TRK[l].size());
        TRK[l].push_back(v * KS);
      }
      LI[l].t0 = TRK[l].front();
      LI[l].tp = 36 * KS;
      LI[l].tn = int(TRK[l].size());
      OCC[l].init(l, DIEX);
      CUT[l].init(l);
    }
    const int row = 951597 - 933660, inward = 951633 - 933660, shift = 287280;
    Net victim{}, owner{};
    victim.segs = {{0, row * KS, (304929 - shift) * KS, (305991 - shift) * KS}};
    victim.vias = {{1, row * KS, (304929 - shift) * KS}};
    owner.segs = {{0, inward * KS, (305073 - shift) * KS, (305082 - shift) * KS}};
    NETS = {victim, owner};
    OCC[0].add(inward * KS, (304943 - shift) * KS, (305465 - shift) * KS, 1); // B pin
    snapshotFixed();
    prepareBoard();
    static const Patch none;
    View board{none, none};
    Witness corner{0, row, 304943 - shift, 1};
    assert(windowErrors(0, layouts[0], board).count(corner));
    Tree longer = layouts[1];
    longer.runs[0].a = (304942 - shift) * KS + LI[0].pad;
    Patch grown{{1, longer}};
    View after{none, grown};
    // The per-interval test used before closure still reports the pin end.
    assert(windowErrors(0, layouts[0], after).count(corner));
    unitedCorners = true;
    assert(windowErrors(0, layouts[0], board).count(corner));
    assert(!windowErrors(0, layouts[0], after).count(corner));
    assert(windowErrors(1, longer, after).empty());
    unitedCorners = false;
  }
  // A VIA12 whose M1 pin shows only partly inside a worker. Four calibrated
  // geometries (an ICGx2p67DC ENA pin in N, S, FN, FS) have one visible
  // rectangle that the pad overlaps: no separate piece of the pin is near
  // it, yet DRT reports a V1 Cut Short on each via tile and none on the
  // cell alone. Each is refused at the worker edge, and accepted away from
  // it (the control). Geometry DRT accepts stays accepted at the edge.
  {
    configureWindows({570, 570}, {0, 0}, 2000);
    const int across = pinPadAcross(false);
    auto at = [&](int side) { // a cut column 10 nm inside a worker edge on the given side
      for (int x = 8000; x < 16000; ++x)
        if (boundarySide(x, across, rule::upperPad[0]) == side && boundarySide(x, 9, 10) == side)
          return x;
      assert(false);
      return 0;
    };
    auto safe = [&](int x, array<int, 4> r) {
      pinGeometry = {{{{0, x + r[0], 5000 + r[1], x + r[2], 5000 + r[3]}, 0}}};
      return pinViewSafe(0, 0, Cand{5000 * KS, x * KS, 0});
    };
    const array<int, 4> unsafe[] = {{-54, -16, 9, 3}, {-54, -3, 9, 16}, {-10, -16, 53, 3}, {-10, -3, 53, 16}};
    for (auto r : unsafe) {
      int side = r[0] < -10 ? -1 : 1;
      assert(!safe(at(side), r));
      assert(safe(at(side) + 40, r) && safe(at(side) - 40, r));
    }
    for (auto r : {array<int, 4>{-63, 8, 9, 26}, {-9, 10, 63, 28}, {-31, -10, 9, 17}, {-10, -17, 30, 10}})
      assert(safe(at(r[0] < -10 ? -1 : 1), r));
    pinGeometry.clear();
  }
  cout << "Worker-boundary and via-pad regression passed\n";
}
