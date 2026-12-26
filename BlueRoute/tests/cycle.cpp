// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "technology.hpp"
#include "brx/moves.hpp"
#include <cassert>

int main() {
  loadTechnology();
  using namespace brx;
  DIEX = DIEY = 2048 * KS;
  for (int l = 0; l < NL; ++l) {
    TIX[l].assign(DIEX + 1, -1);
    int pitch = rule::pitch[l] * KS;
    for (int a = 45 * KS; a < DIEX; a += pitch) {
      TIX[l][a] = TRK[l].size();
      TRK[l].push_back(a);
    }
    LI[l].tn = TRK[l].size();
    LI[l].tp = pitch;
    OCC[l].init(l, DIEX);
    CUT[l].init(l);
  }
  // Three overlapping parallel M3 trunks whose two terminals both prefer
  // the next occupied track. No net can slide there independently.
  for (int id = 0; id < 3; ++id) {
    int tr = TRK[1][4 + id], goal = TRK[1][4 + (id + 1) % 3];
    int a = TRK[0][3 + 2 * id], b = TRK[0][18 + 2 * id];
    Net n{};
    n.segs = {{1, tr, a, b}};
    for (int site : {a, b}) {
      Cand c{site, goal, 0};
      Term p;
      p.acc = {c};
      p.refineAccess = {c};
      p.chosen = 0;
      n.terms.push_back(p);
      n.segs.push_back({0, site, min(goal, tr), max(goal, tr)});
      n.vias.push_back({0, site, goal});
      n.vias.push_back({1, site, tr});
    }
    NETS.push_back(n);
  }
  snapshotFixed();
  prepareBoard();
  Patch unchanged;
  Request r{{unchanged, unchanged}, 0, 0, false};
  auto p = Move("cycle", cycle).attempt(r);
  assert(p.size() == 3);
  Cost gain;
  for (auto &[id, t] : p) {
    gain = gain + (cost(layouts[id]) - cost(t));
    Patch solo{{id, t}};
    assert(!legalize({}, solo));
  }
  assert(gain.wire > 0 && gain.vias == 0);
  publish(p);
  for (auto &[id, t] : p)
    assert(connected(id, layouts[id]));
  cout << "Joint three-net rotation passed\n";
}
