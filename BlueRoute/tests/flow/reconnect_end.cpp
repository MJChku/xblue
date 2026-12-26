// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "../technology.hpp"
#include "brx/physical.hpp"
#include "brx/window_rules.hpp"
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
  const int row = 492 * KS, col = 588 * KS, otherCol = 732 * KS;
  Net net{};
  net.segs = {{1, col, row - 144 * KS, row + 144 * KS},
              {2, row, col, otherCol},
              {3, otherCol, row - 144 * KS, row + 144 * KS}};
  net.vias = {{2, row, col}, {3, row, otherCol}};
  pinGeometry.resize(1);
  for (auto s : {net.segs.front(), net.segs.back()})
    for (int contact : {s.a, s.b}) {
      Term p;
      p.ioL = s.L;
      p.iot = s.t;
      p.ioa = contact;
      int x = s.t / KS, y = contact / KS;
      pinGeometry[0].push_back({{s.L + 1, x - 9, y - 9, x + 9, y + 9}, int(net.terms.size())});
      net.terms.push_back(p);
    }
  NETS.push_back(net);
  // A stationary wire faces the left endpoint. Its same-track neighbor
  // prevents extending the witness wire to overlap it.
  OCC[2].add(row + 48 * KS, 372 * KS, 556 * KS, -2);
  OCC[2].add(row, 400 * KS, 510 * KS, -2);
  snapshotFixed();
  prepareBoard();
  Patch empty;
  View board{empty, empty};
  auto errors = physicalErrors(0, layouts[0], board);
  assert(errors.size() == 1);
  bool fixed = reconnectEnd(0, *errors.begin());
  assert(fixed);
  assert(physicalErrors(0, layouts[0], board).empty());
  exportBoard();
  assert(terminalsJoined(0, NETS[0]));
  // The four fixed terminals remain on the original two trunks.
  for (auto &p : NETS[0].terms)
    assert(any_of(NETS[0].segs.begin(), NETS[0].segs.end(),
                  [&](Seg s) { return p.ioL == s.L && s.t == p.iot && contains(s, p.ioa); }));
  cout << "A local reconnect retained both terminal subtrees\n";
}
