// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
// Termination of local closure (the shipbugs BoomCore hang: "sweep 255854
// resolved 3 remaining 3" for 4.4 h). Two foreign M2 runs face each other
// on neighbouring tracks, one witness on each net. The repair of either
// swaps the two tracks: it "resolves" its witness and recreates both, so
// the two repairs undo each other every sweep. Closure must stop when a
// sweep finds no fewer witnesses than the one before, and throw while any
// remain, instead of sweeping forever.
#include "../technology.hpp"
#include "brx/physical.hpp"
#include "brx/window_rules.hpp"
#include <cstdio>
#include <cstring>

using namespace brx;
static int repairs = 0;
static bool swapTracks(int, Witness) {
  ++repairs;
  Patch edit{{0, layouts[0]}, {1, layouts[1]}};
  std::swap(edit.at(0).runs[0].t, edit.at(1).runs[0].t);
  publish(edit);
  return true;
}
int main() {
  loadTechnology();
  DIEX = DIEY = 6000 * KS;
  for (int l = 0; l < NL; ++l) {
    TIX[l].assign(DIEX + 1, -1);
    TRK[l].clear();
    for (int i = 0; i < 5; ++i) {
      int t = (45 + i * rule::pitch[l]) * KS;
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
  r2on = true;
  bool stopped = false;
  try {
    closeWindows(swapTracks);
  } catch (const std::exception &e) {
    stopped = strstr(e.what(), "no progress") != nullptr;
    std::printf("closure stopped: %s\n", e.what());
  }
  r2on = false;
  // Sweep 0 finds 2 and repairs 2, sweep 1 finds 2 again: stop there.
  bool ok = stopped && repairs == 4;
  std::printf("repairs %d %s\n", repairs, ok ? "ok" : "FAILED");
  return ok ? 0 : 1;
}
