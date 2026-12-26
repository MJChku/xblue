// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "../technology.hpp"
#include "brx/physical.hpp"
#include "brx/window_rules.hpp"
#include <cassert>
#include <cstring>
using namespace brx;
// Two landings of one net on a track whose wire lies outside a worker that
// admits both vias through their lower plates: the worker sees two pads
// closer than the end spacing (ASAP7 L1S0, g1253). moveContactToRun drops
// one cut and carries the run it joined along its own track to a parallel
// run of the net on a track no worker cuts this way. One scenario per
// process (argv[1]); the board is global.
//   move      the edit resolves the witness, the net stays joined.
//   physical  the only edit that clears the worker witness keeps a physical
//             witness (facing a fixed wire): it must not count as fixed.
//   floating  the cut is the only link of a terminal-free group (jog, an M4
//             run above it, an M2 stub) to the tree: moving it would leave
//             that group floating.
//   lead      on M4 (minimum parallel run 44 nm), the move shortens the jog
//             beside a fixed lead to a parallel run under the minimum.
namespace {
struct Fixture {
  int l, adj, T, T2, side, inward, a1, a2;
};
Fixture board(int l) {
  loadTechnology();
  DIEX = DIEY = 8000 * KS;
  for (int k = 0; k < NL; ++k) {
    TIX[k].assign(DIEX + 1, -1);
    LI[k].tp = rule::pitch[k] * KS;
    for (int tr = 12 * KS; tr < DIEX; tr += LI[k].tp) {
      TIX[k][tr] = TRK[k].size();
      TRK[k].push_back(tr);
    }
    LI[k].tn = TRK[k].size();
    OCC[k].init(k, DIEX);
    CUT[k].init(k);
  }
  Fixture f{};
  f.l = l;
  f.adj = l - 1;
  // A worker edge (7 x 570 cells, 2000 halo) just below a track of layer l:
  // beyond its wire, within the reach of the lower plate of a cut onto it.
  assert(rule::lowerPad[l] > rule::halfWidth[l]);
  int edge = TRK[l][60] / KS - rule::halfWidth[l] - 1, origin = ((edge - 2000) % 3990 + 3990) % 3990;
  configureWindows({570, 570}, {origin, origin}, 2000);
  auto side = [&](int track) { return boundarySide(track / KS, rule::halfWidth[l], rule::lowerPad[l], LI[l].vert); };
  f.T = TRK[l][60];
  f.inward = side(f.T);
  assert(f.inward);
  // A parallel track four or more away, clear of every worker edge.
  f.T2 = -1;
  for (int d : {4, -4, 5, -5, 6, -6})
    if (int c = f.T + d * LI[l].tp; !side(c) && !side(c - LI[l].tp) && !side(c + LI[l].tp)) {
      f.T2 = c;
      break;
    }
  assert(f.T2 > 0);
  f.side = f.T2 > f.T ? 1 : -1;
  // Two cuts the fewest adj pitches apart whose upper pads leave a gap
  // below the end spacing.
  f.a1 = TRK[f.adj][100];
  int n = 1;
  while (n * rule::pitch[f.adj] <= 2 * rule::upperPad[l])
    ++n;
  assert(!rule::separatedEnds(n * rule::pitch[f.adj] - 2 * rule::upperPad[l], l));
  f.a2 = TRK[f.adj][100 + n];
  return f;
}
void port(Net &net, int L, int t, int a) {
  Term q;
  q.ioL = L;
  q.iot = t;
  q.ioa = a;
  Via v = crossing(0, L, t, a);
  int x = v.y / KS, y = v.x / KS; // DEF axes: internal coordinates are transposed
  pinGeometry[0].push_back({{L + 1, x - 9, y - 9, x + 9, y + 9}, int(net.terms.size())});
  net.terms.push_back(q);
}
Witness gapWitness(const Fixture &f) {
  Patch empty;
  View view{empty, empty};
  for (auto w : windowErrors(0, layouts[0], view))
    if (w.layer == f.l && w.track * KS == f.T && w.neighbor == 0)
      return w;
  assert(!"no own-landing gap witness");
  return {};
}
bool hasCut(Via c) {
  const auto &t = layouts[0];
  return any_of(t.cuts.begin(), t.cuts.end(), [&](Via v) { return key(v) == key(c); });
}
// The fixture of scenario "move" on layer l: a run r1 on adj (pin at Tx)
// cut onto the jog at a1, the jog on T (pin at its far end), a run r2 on
// adj cut onto the jog at a2 and onto the parallel run on T2 (pin).
Net basic(const Fixture &f, int jogEnd) {
  int l = f.l, adj = f.adj, p = LI[adj].tp, Tx = f.T - f.side * 3 * LI[l].tp;
  Net net{};
  net.segs = {{adj, f.a1, min(Tx, f.T), max(Tx, f.T)},
              {l, f.T, f.a1, jogEnd},
              {adj, f.a2, min(f.T, f.T2), max(f.T, f.T2)},
              {l, f.T2, f.a1, f.a2 + 3 * p}};
  net.vias = {crossing(l, l, f.T, f.a1), crossing(l, l, f.T, f.a2), crossing(l, l, f.T2, f.a2)};
  pinGeometry.resize(1);
  port(net, adj, f.a1, Tx);
  if (jogEnd > f.a2)
    port(net, l, f.T, jogEnd);
  port(net, l, f.T2, f.a2 + 3 * p);
  return net;
}
void start(Net net) {
  NETS.push_back(net);
  assert(terminalsJoined(0, NETS[0]));
  snapshotFixed();
  prepareBoard();
}
} // namespace
int main(int argc, char **argv) {
  assert(argc == 2);
  string scenario = argv[1];
  Patch empty;
  View view{empty, empty};
  if (scenario == "move") {
    auto f = board(1);
    start(basic(f, f.a2 + 6 * LI[f.adj].tp));
    auto w = gapWitness(f);
    assert(moveContactToRun(0, w));
    assert(!windowErrors(0, layouts[0], view).count(w) && physicalErrors(0, layouts[0], view).empty());
    assert(!hasCut(crossing(f.l, f.l, f.T, f.a1)) && hasCut(crossing(f.l, f.l, f.T2, f.a1)));
    exportBoard();
    assert(terminalsJoined(0, NETS[0]) && !floatingConductors(0, NETS[0]));
    cout << "contact to run: one contact moved to a parallel run\n";
  } else if (scenario == "physical") {
    // A pin on the jog at a1 keeps the jog's extent when the cut there
    // moves: only the worker witness (the exposed pad) goes. A fixed wire on
    // the next track out faces the jog's low end; that physical witness
    // survives every edit, so passing it must not publish the move.
    auto f = board(1);
    Net net = basic(f, f.a2 + 6 * LI[f.adj].tp);
    port(net, f.l, f.T, f.a1);
    start(net);
    int lo = (f.a1 - LI[f.l].pad) / KS;
    OCC[f.l].add(f.T - f.inward * LI[f.l].tp, (lo - 200) * KS, (lo - 2) * KS, -2);
    snapshotFixed();
    set<Witness> physical = physicalErrors(0, layouts[0], view);
    Witness facing{-1, -1, -1, -1};
    for (auto w : physical)
      if (w.layer == f.l && w.track * KS == f.T && w.along == lo && w.neighbor == -2)
        facing = w;
    assert(facing.layer == f.l);
    auto before = layouts[0];
    bool moved = moveContactToRun(0, facing);
    assert(!moved);
    assert(physicalErrors(0, layouts[0], view).count(facing));
    assert(before.cuts.size() == layouts[0].cuts.size() &&
           equal(before.cuts.begin(), before.cuts.end(), layouts[0].cuts.begin(),
                 [](Via a, Via b) { return key(a) == key(b); }));
    cout << "contact to run: a surviving physical witness is not fixed\n";
  } else if (scenario == "floating") {
    // r1 already reaches the parallel run; the jog, an upper run on it and
    // a stub at a2 hang off r1 through the one cut at a1.
    auto f = board(1);
    int l = f.l, adj = f.adj, Tx = f.T - f.side * 3 * LI[l].tp, up = l + 1;
    int upTrack = -1; // a layer-l+1 track just past a2, on the jog
    for (int tr : TRK[up])
      if (tr > f.a2 && tr - f.a2 < LI[adj].tp) {
        upTrack = tr;
        break;
      }
    assert(upTrack > 0);
    Net net{};
    net.segs = {{adj, f.a1, min(Tx, f.T2), max(Tx, f.T2)},
                {l, f.T, f.a1, upTrack},
                {adj, f.a2, min(f.T, f.T + f.inward * LI[l].tp), max(f.T, f.T + f.inward * LI[l].tp)},
                {up, upTrack, min(f.T, f.T - f.side * 3 * LI[l].tp), max(f.T, f.T - f.side * 3 * LI[l].tp)},
                {l, f.T2, f.a1 - 3 * LI[adj].tp, f.a1}};
    net.vias = {crossing(l, l, f.T, f.a1), crossing(l, l, f.T2, f.a1), crossing(l, l, f.T, f.a2),
                crossing(up, l, f.T, upTrack)};
    pinGeometry.resize(1);
    port(net, adj, f.a1, Tx);
    port(net, l, f.T2, f.a1 - 3 * LI[adj].tp);
    start(net);
    assert(!floatingConductors(0, NETS[0]));
    auto w = gapWitness(f);
    moveContactToRun(0, w);
    exportBoard();
    assert(terminalsJoined(0, NETS[0]) && !floatingConductors(0, NETS[0]));
    assert(hasCut(crossing(l, l, f.T, f.a1)));
    cout << "contact to run: no edit leaves a terminal-free group floating\n";
  } else if (scenario == "lead") {
    // On M4 the jog runs on past a2 to its pin. A fixed lead on the next
    // track out ends just past a2: the jog overlaps it by enough, the jog
    // cut back to a2 would not.
    auto f = board(2);
    int p = LI[f.adj].tp, overlap = rule::minimumOverlap(f.l);
    assert(overlap > 0);
    start(basic(f, f.a2 + 6 * p));
    int lo = f.a2 - LI[f.l].pad;
    OCC[f.l].add(f.T - f.inward * LI[f.l].tp, f.a1 - 40 * p, lo + overlap / 2, -2);
    snapshotFixed();
    assert(shortRunsBesideFixed(0, layouts[0]).empty());
    auto w = gapWitness(f);
    moveContactToRun(0, w);
    assert(shortRunsBesideFixed(0, layouts[0]).empty());
    assert(hasCut(crossing(f.l, f.l, f.T, f.a1)));
    cout << "contact to run: no jog cut back beside a fixed lead to a short run\n";
  } else
    assert(!"unknown scenario");
}
