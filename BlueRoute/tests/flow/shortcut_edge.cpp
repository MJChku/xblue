// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
// Contact-graph shortcut between two parallel runs whose overlap lies past
// the last track of the adjacent layer. trackCeil returns the position one
// pitch past that track there, which is no track: reading its occupancy
// indexed the bins with track index -1 (nangate45 dynamic_node: metal9's
// last track is one 3.2 um pitch inside the die; tight crashed in refine).
#include "../technology.hpp"
#include "brx/moves.hpp"
#include <cassert>

int main() {
  loadTechnology();
  using namespace brx;
  DIEX = DIEY = 1600 * KS;
  const int L = 1, up = L + 1;
  for (int l = 0; l < NL; ++l) {
    TIX[l].assign(DIEX + 1, -1);
    LI[l].tp = rule::pitch[l] * KS;
    // The layer above L stops at half the die, as a coarse layer's last
    // track can sit more than a pitch inside the die edge.
    int end = l == up ? DIEX / 2 : DIEX;
    for (int tr = 12 * KS; tr < end; tr += LI[l].tp) {
      TIX[l][tr] = TRK[l].size();
      TRK[l].push_back(tr);
    }
    LI[l].tn = TRK[l].size();
    OCC[l].init(l, DIEX);
    CUT[l].init(l);
  }
  int past = TRK[up].back() + LI[up].tp; // trackCeil's value past the last track
  assert(!onTrack(up, past));
  // Two runs of one net on neighbouring L tracks, overlapping only beyond
  // the last track of the layer above; the lower layer has tracks there.
  int lo = TRK[up].back() + 1, hi = past + LI[up].tp / 2;
  Tree t;
  t.runs = {{L, TRK[L][10], lo, hi}, {L, TRK[L][11], lo, hi}};
  NETS.resize(1);
  NETS[0].name = "n";
  Tree s = shortcut(0, t, 8 * LI[L].tp);
  for (auto r : s.runs)
    assert(onTrack(r.L, r.t));
  cout << "Shortcut past the last track of the adjacent layer passed\n";
}
