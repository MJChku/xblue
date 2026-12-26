// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
// R2 on the actual track grid (ported from the shipbugs lane, 86c69df).
// Two foreign M2 runs on neighbouring tracks face each other 10 nm apart.
// The occupancy refuses them at a 36 nm and at a 37 nm track step. The
// physical check must see the same neighbour track (not one LEF pitch
// away), so that local closure repairs the pair instead of exporting it.
#include "../technology.hpp"
#include "brx/physical.hpp"
#include "brx/window_rules.hpp"
#include <cstdio>

using namespace brx;
static size_t witnesses() {
  static const Patch empty;
  View view{empty, empty};
  size_t n = 0;
  for (int id = 0; id < int(layouts.size()); ++id)
    n += physicalErrors(id, layouts[id], view).size() + windowErrors(id, layouts[id], view).size();
  return n;
}
static void board(int step) {
  DIEX = DIEY = 6000 * KS;
  NETS.clear();
  pinGeometry.clear();
  for (int l = 0; l < NL; ++l) {
    TIX[l].assign(DIEX + 1, -1);
    TRK[l].clear();
    for (int i = 0; i < 5; ++i) {
      int t = (45 + i * (l ? rule::pitch[l] : step)) * KS;
      TIX[l][t] = i;
      TRK[l].push_back(t);
    }
    LI[l].tn = 5;
    LI[l].tp = TRK[l][1] - TRK[l][0];
    OCC[l].init(l, DIEX);
    CUT[l].init(l);
  }
  NETS.resize(2);
  pinGeometry.resize(2);
  int pad = LI[0].pad;
  NETS[0].segs.push_back({0, TRK[0][1], 100 * KS + pad, 400 * KS - pad});
  NETS[1].segs.push_back({0, TRK[0][2], 410 * KS + pad, 800 * KS - pad});
  snapshotFixed();
  prepareBoard();
}
int main() {
  loadTechnology();
  int failures = 0;
  for (int step : {36, 37}) {
    r2on = false;
    board(step);
    r2on = true;
    bool refused = !OCC[0].isFree(TRK[0][1], 100 * KS, 400 * KS, 0);
    size_t found = witnesses();
    closeWindows();
    size_t left = witnesses();
    bool ok = refused && found == 2 && left == 0;
    std::printf("M2 step %d nm: occupancy refuses=%d witnesses=%zu after closure=%zu %s\n", step, refused, found,
                left, ok ? "ok" : "FAILED");
    failures += !ok;
  }
  r2on = false;
  return failures ? 1 : 0;
}
