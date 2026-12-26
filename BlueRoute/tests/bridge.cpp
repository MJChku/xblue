// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "technology.hpp"
#include "brx/physical.hpp"
#include "brx/polygon_fit.hpp"
#include <cassert>

using namespace brx;
int main() {
  loadTechnology();
  DIEX = DIEY = 1600 * KS;
  for (int l = 0; l < NL; ++l) {
    TIX[l].assign(DIEX + 1, -1);
    LI[l].tp = rule::pitch[l] * KS;
    for (int tr = 12 * KS; tr < DIEX; tr += LI[l].tp) {
      TIX[l][tr] = TRK[l].size();
      TRK[l].push_back(tr);
    }
    LI[l].tn = TRK[l].size();
    OCC[l].init(l, DIEX);
    CUT[l].init(l);
  }
  int row = 492 * KS, col = 588 * KS;
  Net n{};
  n.segs = {{1, col, row - 120 * KS, row}, {2, row, col, col}, {3, col, row, row + 120 * KS}};
  n.vias = {{2, row, col}, {3, row, col}};
  for (auto s : {n.segs.front(), n.segs.back()}) {
    Term port;
    port.ioL = s.L;
    port.iot = col;
    port.ioa = s.L == 1 ? s.a : s.b;
    n.terms.push_back(port);
    int x = col / KS, y = port.ioa / KS;
    pinGeometry.resize(1);
    pinGeometry[0].push_back({{s.L + 1, x - 9, y - 9, x + 9, y + 9}, int(n.terms.size() - 1)});
  }
  NETS.push_back(n);
  // Only 74 nm remains between the two minimum EOL gaps. Stagger
  // both vias to another row without modifying the two port positions.
  OCC[2].add(row, col - 220 * KS, col - 85 * KS, -2);
  OCC[2].add(row, col + 85 * KS, col + 220 * KS, -2);
  snapshotFixed();
  prepareBoard();
  Patch empty;
  View board{empty, empty};
  Seg stuck = n.segs[1];
  assert(!fitPolygon(0, stuck, board));
  auto errors = physicalErrors(0, layouts[0], board);
  assert(errors.size() == 1);
  assert(moveBridge(0, *errors.begin()));
  assert(physicalErrors(0, layouts[0], board).empty());
  exportBoard();
  assert(terminalsJoined(0, NETS[0]));
  assert(NETS[0].vias.size() == 2);
  cout << "Staggered minimum-area bridge retained both terminals\n";
}
