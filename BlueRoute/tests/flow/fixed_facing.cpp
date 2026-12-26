// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
// Local closure: an M2 end inside a fixed blockage tip's corner keepout
// (ASAP7 swerv_wrapper, net swerv.ifu.bp/_2118_ with the hard NDR rule).
// The run clears the corner only by growing past the tip, which a facing
// net's M2 end blocks. That net's VIA23/M3 trunk can move one M3 track
// right only if a third net's M3 trunk on that track moves too. Closure must
// edit the three nets in one patch (clearFixedFacing: the two trunks trade
// tracks, then the run grows) instead of leaving the witness.
#include "../technology.hpp"
#include "brx/physical.hpp"
#include "brx/window_rules.hpp"
#include <cstdio>
#include <cstring>

using namespace brx;
static size_t witnesses() {
  static const Patch empty;
  View view{empty, empty};
  size_t n = 0;
  for (int id = 0; id < int(layouts.size()); ++id)
    n += physicalErrors(id, layouts[id], view).size() + windowErrors(id, layouts[id], view).size();
  return n;
}
int main() {
  loadTechnology();
  DIEX = DIEY = 3000 * KS;
  // track offsets (nm) as at the swerv spot, shifted: M2 rows 36 nm, M3 36 nm, M4 48 nm
  int offset[NL] = {45, 33, 36, 33, 36, 33};
  for (int l = 0; l < NL; ++l) {
    TIX[l].assign(DIEX + 1, -1);
    TRK[l].clear();
    for (int t = offset[l % 6], i = 0; t < 3000; t += rule::pitch[l], ++i) {
      TIX[l][t * KS] = i;
      TRK[l].push_back(t * KS);
    }
    LI[l].tn = TRK[l].size();
    LI[l].tp = TRK[l][1] - TRK[l][0];
    OCC[l].init(l, DIEX);
    CUT[l].init(l);
  }
  const int T1 = 1017, T0 = T1 - 36, M4a = T1 + 27, M4b = T1 + 75; // M2 rows; M4 tracks
  // the fixed blockage on the M2 row below, from 1284 on
  OCC[0].add(T0 * KS, 1284 * KS, 2192 * KS, -1);
  // fixed M3 on the other tracks near the two trunks: they can only trade places
  for (int x = 1257 - 8 * 36; x <= 1365 + 8 * 36; x += 36)
    if (x != 1257 && x != 1329 && x != 1365)
      OCC[1].add(x * KS, (T1 - 400) * KS, (T1 + 200) * KS, -1);
  NETS.resize(3);
  pinGeometry.resize(3);
  auto run = [](int n, int L, int t, int a, int b) { NETS[n].segs.push_back({L, t * KS, a * KS, b * KS}); };
  // a cut onto layer L's track t at along a (nm)
  auto cut = [](int n, int k, int L, int t, int a) { NETS[n].vias.push_back(crossing(k, L, t * KS, a * KS)); };
  // a fixed terminal (an IO landing) on layer L's track t at along a
  auto port = [](int n, int L, int t, int a) {
    Term q;
    q.ioL = L;
    q.iot = t * KS;
    q.ioa = a * KS;
    Via v = crossing(0, L, t * KS, a * KS);
    int x = v.y / KS, y = v.x / KS; // DEF axes: internal coordinates are transposed
    pinGeometry[n].push_back({{L + 1, x - 9, y - 9, x + 9, y + 9}, int(NETS[n].terms.size())});
    NETS[n].terms.push_back(q);
  };
  // net 0 (_2118_): M2 1131..1257 on T1 from its pin, VIA23 at 1257 to a long M3, VIA34 to M4 going right
  run(0, 0, T1, 1131, 1257);
  run(0, 1, 1257, T1, M4b + 400);
  run(0, 2, M4b, 1257, 2500);
  cut(0, 1, 0, T1, 1257);
  cut(0, 2, 2, M4b, 1257);
  port(0, 0, T1, 1131);
  port(0, 2, M4b, 2500);
  port(0, 1, 1257, M4b + 400); // the long trunk goes on to another terminal
  // net 1 (the clock leaf): pin at 1347 on T1, VIA23 at 1329 left of it, short M3, M4 coming from the left
  run(1, 0, T1, 1329, 1347);
  run(1, 1, 1329, T1, M4a);
  run(1, 2, M4a, 200, 1329);
  cut(1, 1, 0, T1, 1329);
  cut(1, 2, 2, M4a, 1329);
  port(1, 0, T1, 1347);
  port(1, 2, M4a, 200);
  // net 2 (_2050_): an M3 trunk on the track right of net 1's
  // from an M2 stub far below (its pin) up past both M2 rows to an M4
  run(2, 0, T1 - 324, 1365, 1450);
  run(2, 1, 1365, T1 - 324, T1 + 140);
  run(2, 2, M4a - 336, 1365, 2600);
  cut(2, 1, 0, T1 - 324, 1365);
  cut(2, 2, 2, M4a - 336, 1365);
  port(2, 0, T1 - 324, 1450);
  port(2, 2, M4a - 336, 2600);
  snapshotFixed();
  prepareBoard();
  r2on = true;
  size_t found = witnesses();
  // Either displaced trunk may be protected. The same witness then has
  // no legal three-net patch and all board versions must stay unchanged.
  anyNdr = true;
  ndrClass.assign(3, -1);
  ndrSpacing.resize(1);
  static const Patch empty;
  View current{empty, empty};
  auto fixed = physicalErrors(0, layouts[0], current);
  fixed.merge(windowErrors(0, layouts[0], current));
  for (int guarded : {1, 2}) {
    ndrClass[guarded] = 0;
    for (auto w : fixed)
      if (clearFixedFacing(0, w) || versions != vector<unsigned>(3, 0))
        return 1;
    ndrClass[guarded] = -1;
  }
  anyNdr = false;
  bool threw = false;
  try {
    closeWindows();
  } catch (const std::exception &e) {
    threw = true;
    std::printf("closure: %s\n", e.what());
  }
  size_t left = witnesses();
  r2on = false;
  bool ok = found > 0 && !threw && left == 0;
  std::printf("fixed facing: witnesses %zu, after closure %zu %s\n", found, left, ok ? "ok" : "FAILED");
  for (int n = 0; n < 3; ++n)
    for (auto s : layouts[n].runs)
      std::printf("  net %d M%d t%d %d..%d\n", n, s.L + 2, s.t / KS, s.a / KS, s.b / KS);
  return ok ? 0 : 1;
}
