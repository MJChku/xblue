// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "../technology.hpp"
#include "brx/constructor.hpp"
#include "brx/physical.hpp"
#include <cassert>

// A terminal walled in by another net's halo claims (ng45 L4S0: the M7
// coupling halos of a clock net around net518's pin, NDR halos at M4 around
// net473's). Halos are claims, not metal: the last bridge crosses them and
// every halo stretch it leaves clear is claimed again.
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
  const int L = 3, col = TRK[L][TRK[L].size() / 2], near = 400 * KS, far = 1200 * KS, gap = 60 * KS,
            wall = 100 * KS;
  Net n{};
  n.name = "trapped";
  pinGeometry.resize(2);
  for (int a : {near, far}) {
    Term port;
    port.ioL = L;
    port.iot = col;
    port.ioa = a;
    int x = col / KS, y = a / KS;
    pinGeometry[0].push_back({{L + 1, x - 9, y - 9, x + 9, y + 9}, int(n.terms.size())});
    n.terms.push_back(port);
  }
  n.opens = 1;
  NETS.push_back(n);
  // The clock net's halo: across the trapped port's track on both sides,
  // on the neighbouring tracks, and over every crossing above and below.
  Net clock{};
  clock.name = "clock";
  clock.halo = clock.crit = true;
  auto claim = [&](int l, int t, int lo, int hi) {
    OCC[l].add(t, lo, hi, 1);
    clock.haloIv.push_back({l, t, lo, hi});
  };
  claim(L, col, near - wall, near - gap);
  claim(L, col, near + gap, near + wall);
  for (int d : {-2, -1, 1, 2})
    claim(L, trackStep(L, col, d), near - wall, near + wall);
  for (int l : {L - 1, L + 1})
    for (int t = trackCeil(l, near - wall); onTrack(l, t) && t <= near + wall; t = trackStep(l, t, 1))
      claim(l, t, col - wall, col + wall);
  NETS.push_back(clock);
  const size_t claims = NETS[1].haloIv.size();
  assert(!terminalsJoined(0, NETS[0]));
  if (!joinComponents(0, true)) {
    cerr << "FAILED: no bridge joins a terminal walled in only by another net's halo\n";
    return 1;
  }
  assert(terminalsJoined(0, NETS[0]));
  // The bridge took some of the halo; the rest is claimed again, and
  // every claim is free of the bridge's metal.
  auto &halo = NETS[1].haloIv;
  assert(!halo.empty() && halo.size() <= claims + NETS[0].segs.size());
  for (auto s : NETS[0].segs)
    for (auto [l, t, lo, hi] : halo)
      assert(!(l == s.L && t == s.t && lo < s.b + LI[l].pad && hi > s.a - LI[l].pad));
  cout << "a terminal walled in by a halo joins across it (" << NETS[0].segs.size() << " runs, " << halo.size()
       << " of " << claims << " halo claims kept)\n";
}
