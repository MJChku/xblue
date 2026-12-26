// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "../technology.hpp"
#include "brx/physical.hpp"
#include "brx/window_rules.hpp"
#include <cassert>
using namespace brx;
// cva6 net41840 (ship9 + brxfail): two M6 rows of a net joined by an M7
// bypass, and an M5 stub hanging from the upper row by a single V5.
// reconnectV5 removes that V5; the terminals stay joined through M7, so the
// trimmed tree was published with the stub cut off: a floating M5 wire in
// the DEF. The stub must go with its cut.
// Also: same-layer metal that meets a pin only at a corner is not joined.
int main() {
  loadTechnology();
  DIEX = DIEY = 8000 * KS;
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
  const int m3 = 1, m5 = 3, m6 = 4, m7 = 5;
  // M6 rows R1 < R2 (tracks of m6), M5 and M7 columns (tracks of m5 / m7).
  const int R1 = TRK[m6][20], R2 = TRK[m6][24];
  const int X0 = TRK[m5][10], Xs = TRK[m5][30], X1 = TRK[m5][50];
  const int Xm = TRK[m7][int(lower_bound(TRK[m7].begin(), TRK[m7].end(), Xs) - TRK[m7].begin()) - 2];
  Net net{};
  net.segs = {{m6, R1, X0, Xs},  // lower row, from terminal A
              {m6, R2, Xm, X1},  // upper row, to terminal B
              {m7, Xm, R1, R2},  // the M7 bypass leg
              {m5, Xs, R1, R2}}; // the stub, held by one V5 on the upper row
  const Via v5 = crossing(m6, m5, Xs, R2);
  net.vias = {crossing(m7, m7, Xm, R1), crossing(m7, m7, Xm, R2), v5};
  net.routingTop = m7;
  pinGeometry.resize(1);
  auto port = [&](int L, int t, int a) {
    Term q;
    q.ioL = L;
    q.iot = t;
    q.ioa = a;
    Via v = crossing(0, L, t, a);
    int x = v.y / KS, y = v.x / KS; // DEF axes: internal coordinates are transposed
    pinGeometry[0].push_back({{L + 1, x - 9, y - 9, x + 9, y + 9}, int(net.terms.size())});
    net.terms.push_back(q);
  };
  port(m6, R1, X0);
  port(m6, R2, X1);
  NETS.push_back(net);
  assert(terminalsJoined(0, NETS[0]));
  assert(floatingConductors(0, NETS[0]) == 0);
  snapshotFixed();
  prepareBoard();
  assert(reconnectV5(0, v5, SIZE_MAX));
  const auto &t = layouts[0];
  Net after = NETS[0];
  after.segs = t.runs;
  after.vias = t.cuts;
  assert(terminalsJoined(0, after));
  assert(floatingConductors(0, after) == 0);
  assert(none_of(t.runs.begin(), t.runs.end(), [&](Seg s) { return s.L == m5; }));
  cout << "A V5 removed under a hanging M5 stub takes the stub along\n";

  // Corner-only contact: a pin square that meets the emitted M2 wire at one
  // corner point is not joined to it; one sharing a stretch of its edge is.
  const int m2 = 0;
  Net lone{};
  lone.segs = {{m2, TRK[m2][60], TRK[m3][40], TRK[m3][44]}};
  Term q;
  q.ioL = m2;
  q.iot = TRK[m2][60];
  q.ioa = TRK[m3][40];
  lone.terms = {q};
  NETS.push_back(lone);
  pinGeometry.push_back({});
  const int id = NETS.size() - 1;
  auto wires = emission(lone, id).wires;
  assert(wires.size() == 1);
  const auto w = wires[0];
  const int p = LI[w.layer].ext / KS, L = w.layer + 1;
  const Rectangle r{L, min(w.x1, w.x2) - p, min(w.y1, w.y2) - p, max(w.x1, w.x2) + p, max(w.y1, w.y2) + p};
  pinGeometry[id] = {{{L, r.x2, r.y2, r.x2 + 18, r.y2 + 18}, 0}};
  assert(floatingConductors(id, lone) == 1);
  pinGeometry[id] = {{{L, r.x2 - 5, r.y2, r.x2 + 13, r.y2 + 18}, 0}};
  assert(floatingConductors(id, lone) == 0);
  cout << "Corner-only contact joins nothing; a shared edge joins\n";
}
