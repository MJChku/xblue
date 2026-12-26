// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
// clearRegion retracts a blocker that will not shove aside by shoving the
// perpendicular run at its end. A failed attempt on one perpendicular can
// merge runs and move the last run into a slot the scan has passed: the
// only movable run was never tried (review of shipping-occfix.patch).
// Net 1's M3 blocker is fixed at its left end. At its right end an M2 run
// crosses it, and an M4 run, last, joins it through a via. The M2 shove
// first absorbs the overlapping M2 fragment at index 0, which moves M4
// there, then fails on the fixed pin via. M4 must still be tried.
#include "../technology.hpp"
#include "brx/constructor.hpp"
int main() {
  loadTechnology();
  DIEX = DIEY = 1200 * KS;
  for (int l = 0; l < NL; ++l) {
    TIX[l].assign(DIEX + 1, -1);
    TRK[l].clear();
    for (int t = 0; t <= 1200; ++t) {
      bool valid = l == 0   ? (t > 0 && (t % 270 == 0 || (t % 270 >= 45 && (t % 270 - 45) % 36 == 0)))
                   : l == 1 ? (t % 36 == 9)
                   : l < 4  ? (t % 48 == 12)
                            : (t % 64 == 16);
      if (valid) {
        TIX[l][t * KS] = TRK[l].size();
        TRK[l].push_back(t * KS);
      }
    }
    LI[l].tn = TRK[l].size();
    LI[l].tp = rule::pitch[l] * KS;
    OCC[l].init(l, DIEX);
    CUT[l].init(l);
  }
  NETS.resize(2);
  Net &n = NETS[1];
  n.name = "n";
  auto wire = [&](int l, int t, int a, int b) {
    n.segs.push_back({l, t * KS, a * KS, b * KS});
    OCC[l].add(t * KS, a * KS - LI[l].pad, b * KS + LI[l].pad, 1);
  };
  auto via = [&](int k, int x, int y) {
    n.vias.push_back({k, x * KS, y * KS});
    CUT[k].add(x * KS, y * KS, 1);
  };
  wire(0, 540, 657, 801); // overlaps the crossing M2 run beyond the region
  wire(0, 540, 441, 693); // the first perpendicular at the blocker's end
  wire(1, 441, 270, 540); // the blocker, fixed at its left end
  wire(1, 657, 270, 540); // joins M2 and M4 on another track
  wire(2, 540, 441, 657); // the movable perpendicular, last
  via(0, 540, 801);
  via(1, 540, 657);
  via(2, 540, 657);
  via(2, 540, 441);
  Term left;
  left.ioL = 1;
  left.iot = 441 * KS;
  left.ioa = 270 * KS;
  n.terms.push_back(left);
  Term pin;
  pin.acc.push_back({540 * KS, 801 * KS, 0});
  pin.chosen = 0;
  n.terms.push_back(pin);
  static Router router;
  router.curNet = 0;
  bool cleared = router.clearRegion(0, 1, 441 * KS, 535 * KS, 545 * KS);
  int m4 = -1;
  for (auto s : n.segs)
    if (s.L == 2)
      m4 = s.t / KS;
  if (!cleared || m4 == 540) {
    printf("FAIL: the retract skipped the M4 run moved into a scanned slot (cleared %d, M4 on %d)\n", cleared, m4);
    return 1;
  }
  printf("A failed retract that reorders the runs still tries the moved run (M4 540 -> %d)\n", m4);
  return 0;
}
