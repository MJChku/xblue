// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "../technology.hpp"
#include "brx/interval_bridge.hpp"
#include "brx/occupancy.hpp"
#include <cassert>

// ng45 R0B0 net1706: a wave dropped from an M3 column to an M2 track and
// left it one M3 pitch further on. The two V2 cuts of that dip conflict, so
// every path through it fails the path's own cut check, yet the dip claimed
// the free intervals beyond it first and every buildable path needed them.
// Waves with bridgeEntryCuts refuse such a crossing.
//
// Two mirrored pockets on one column Y. In each, the site's row reaches
// only column C0; C0 drops to rows R1 and R2. R1 spans C0..Y with Y one
// pitch from C0 (the dip); R2 spans C0..C3, and C3 drops to R4, which
// enters Y two pitches from C3 (the buildable stair). Each wave's dip
// claims Y first, so without the refusal every meeting carries a dip.
int main() {
  loadTechnology();
  DIEX = DIEY = 4000 * KS;
  for (int l = 0; l < NL; ++l) {
    TRK[l].clear();
    LI[l].tp = rule::pitch[l] * KS;
    TIX[l].assign(DIEX + 1, -1);
    for (int t = LI[l].tp / 4; t < DIEX; t += LI[l].tp) {
      TIX[l][t] = TRK[l].size();
      TRK[l].push_back(t);
    }
    LI[l].tn = TRK[l].size();
    OCC[l].init(l, DIEX);
    CUT[l].init(l);
  }
  // The pockets on M3 rows and M4 columns, where V3 cuts one M4 pitch apart
  // conflict; M2 is walled.
  const int B = 1, U = 2;
  for (int t : TRK[0])
    OCC[0].add(t, 0, LI[0].vert ? DIEY : DIEX, 9);
  const int wall = 9, id = 2, c0 = 20, r0 = 20, rows = 20; // net 9 owns every wall
  const int C0 = TRK[U][c0], Y = TRK[U][c0 + 1], C2 = TRK[U][c0 + 2], C3 = TRK[U][c0 + 3];
  auto row = [&](int side, int k) { return TRK[B][side ? r0 + rows - k : r0 + k]; };
  // track t of layer l is free only within the given spans (coordinates of the crossing layer's tracks)
  auto confine = [&](int l, int t, vector<pair<int, int>> spans) {
    const int gap = OCC[l].S + LI[l].pad;
    sort(spans.begin(), spans.end());
    int a = 0;
    for (auto [first, last] : spans) {
      OCC[l].add(t, a, first - gap, wall);
      a = last + gap;
    }
    OCC[l].add(t, a, LI[l].vert ? DIEY : DIEX, wall);
  };
  auto span = [](int a, int b) { return pair<int, int>{min(a, b), max(a, b)}; };
  // the cut conflicts the pockets rely on
  auto conflict = [&](int t, int a, int u, int b) {
    int x = LI[B].vert ? t : a, y = LI[B].vert ? a : t, x2 = LI[B].vert ? u : b, y2 = LI[B].vert ? b : u;
    return CUT[U].conflict1({x, y, 0}, x2, y2);
  };
  assert(conflict(row(0, 1), C0, row(0, 1), Y));  // the dip
  assert(!conflict(row(0, 4), C3, row(0, 4), Y)); // the stair's turn into Y
  assert(!conflict(row(0, 0), C0, row(0, 2), C0) && !conflict(row(0, 2), C3, row(0, 4), C3));
  for (int t = trackStep(B, row(0, 4), 1); t < row(1, 4); t = trackStep(B, t, 1))
    OCC[B].add(t, 0, LI[B].vert ? DIEY : DIEX, wall); // Y crosses no other M2 track between the pockets
  confine(U, Y, {span(row(0, 1), row(1, 1))});
  for (int side : {0, 1}) {
    confine(B, row(side, 0), {{C0, C0}});
    confine(B, row(side, 1), {{C0, Y}});
    confine(B, row(side, 2), {{C0, C3}});
    confine(B, row(side, 3), {{C3, C3}});
    confine(B, row(side, 4), {{Y, C3}});
  }
  auto pockets = [&](int a, int b) { return vector<pair<int, int>>{span(row(0, a), row(0, b)), span(row(1, a), row(1, b))}; };
  confine(U, C0, pockets(0, 2));
  confine(U, C2, pockets(2, 2));
  confine(U, C3, pockets(2, 4));
  vector<Anchor> from{{-1, B, row(0, 0), C0, {0, 0, -1}}}, to{{-1, B, row(1, 0), C0, {0, 0, -1}}};
  JoiningPath path;
  assert(!bridgeEntryCuts);
  if (intervalBridge(id, U, from, to, path)) {
    cerr << "FAILED: the mirrored dips no longer claim Y first; the test does not exercise bridgeEntryCuts\n";
    return 1;
  }
  bridgeEntryCuts = true;
  bool joined = intervalBridge(id, U, from, to, path);
  bridgeEntryCuts = false;
  if (!joined) {
    cerr << "FAILED: the buildable stair is not found once a wave refuses the dip\n";
    return 1;
  }
  for (size_t i = 0; i < path.cuts.size(); ++i)
    for (size_t j = i + 1; j < path.cuts.size(); ++j)
      assert(path.cuts[i].k != path.cuts[j].k ||
             !CUT[path.cuts[i].k].conflict1({path.cuts[i].x, path.cuts[i].y, 0}, path.cuts[j].x, path.cuts[j].y));
  cout << "waves that refuse an entry-cut conflict find the stair (" << path.runs.size() << " runs, "
       << path.cuts.size() << " cuts)\n";
}
