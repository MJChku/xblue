// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "../technology.hpp"
#include "brx/interval_bridge.hpp"
#include "brx/occupancy.hpp"
#include "brx/physical.hpp"
#include "brx/polygon_fit.hpp"

// reconnectEnd's box at the die edge: free intervals are read within the box
// and the die, so the boxed search takes the path the unboxed one does, the
// one taken before boxes: cuts at (656, 80) and (528, 80) nm. A component span
// that starts 1 nm off the die picked (528, 80) and (208, 80) when the box
// replaced the die bounds (review, round 2).
using namespace brx;
static vector<int> fingerprint(const JoiningPath &p) {
  vector<int> v{p.from.terminal, p.to.terminal};
  for (auto s : p.runs)
    v.insert(v.end(), {s.L, s.t, s.a, s.b});
  v.push_back(-1);
  for (auto c : p.cuts)
    v.insert(v.end(), {c.k, c.x, c.y});
  return v;
}
int main() {
  loadTechnology();
  DIEX = 4096 * KS, DIEY = 8192 * KS;
  for (int l = 0; l < NL; ++l) {
    auto &ly = LI[l];
    int cross = ly.vert ? DIEX : DIEY;
    ly.tp = rule::pitch[l] * KS;
    TIX[l].assign(cross + 1, -1);
    for (int t = ly.tp / 4; t < cross; t += ly.tp) {
      TIX[l][t] = TRK[l].size();
      TRK[l].push_back(t);
    }
    ly.tn = TRK[l].size();
    OCC[l].init(l, ly.vert ? DIEY : DIEX);
    CUT[l].init(l);
  }
  int r = 8 * LI[0].tp, cx = TRK[0].front(), cy = 2944;
  array<int, 4> box{cx - r, cy - r, cx + r, cy + r}; // straddles the die's low edge
  NETS.resize(1);
  pinGeometry.resize(1);
  snapshotFixed();
  prepareBoard();
  Patch empty;
  View board{empty, empty};
  auto pass = [&](Seg s) {
    bool v = LI[s.L].vert;
    return abs(s.t - (v ? cx : cy)) <= r && s.a >= (v ? box[1] : box[0]) && s.b <= (v ? box[3] : box[2]) &&
           fitPolygon(0, s, board, false);
  };
  // two components on M7; one span starts 1 nm (8 units) off the die
  vector<Seg> components[2] = {{{5, 1664, 0, 8}, {5, 4224, 1544, 2120}},
                               {{5, 1664, 1472, 1968}, {5, 5248, 1512, 1824}, {5, 4736, -8, 768}}};
  vector<Anchor> ends[2];
  for (int i : {0, 1})
    for (Seg s : components[i]) {
      int axis = LI[s.L].vert ? cy : cx;
      for (int a : {clamp(axis, s.a, s.b), s.a, s.b})
        ends[i].push_back({-1, s.L, s.t, a, {}});
    }
  auto accept = [&](JoiningPath &p) { return all_of(p.runs.begin(), p.runs.end(), pass); };
  JoiningPath unboxed, boxed;
  bool ok = intervalBridge(0, 5, ends[0], ends[1], unboxed, accept, SIZE_MAX, pass) &&
            intervalBridge(0, 5, ends[0], ends[1], boxed, accept, SIZE_MAX, pass, false, &box) &&
            fingerprint(unboxed) == fingerprint(boxed);
  vector<array<int, 2>> cuts; // DEF nm
  for (auto c : boxed.cuts)
    cuts.push_back({c.y / KS, c.x / KS});
  ok = ok && cuts == vector<array<int, 2>>{{656, 80}, {528, 80}};
  if (!ok) {
    cerr << "FAILED: the boxed search at the die edge takes another path than before boxes\n";
    return 1;
  }
  // Without a box a site off the die still enters, as before boxes.
  vector<Anchor> off{{-1, 5, 1664, -8, {}}}, in{{-1, 5, 1664, 800, {}}};
  JoiningPath plain;
  if (!intervalBridge(0, 5, off, in, plain)) {
    cerr << "FAILED: an unboxed search from 1 nm off the die finds no path\n";
    return 1;
  }
  cout << "interval search at the die edge: boxed path = unboxed path (" << boxed.cuts.size() << " cuts)\n";
}
