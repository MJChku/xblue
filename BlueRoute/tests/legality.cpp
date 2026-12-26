// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "technology.hpp"
#include "brx/moves.hpp"
#include "brx/rules.hpp"
#include "brx/window_rules.hpp"
#include <cassert>

// A two-pin M2 run in an otherwise blank neighborhood. Units are eighths of nm.
using namespace brx;
namespace {
Tree direct(int tr, int a, int b) {
  return {{{0, tr, a, b}}, {{0, tr, a}, {0, tr, b}}, {{tr, a, 0}, {tr, b, 0}}};
}
void addNet(Tree tree) {
  Net n{};
  for (auto p : tree.pins) {
    Term term;
    term.acc = {p};
    term.refineAccess = {p};
    term.chosen = 0;
    n.terms.push_back(term);
  }
  n.segs = tree.runs;
  n.vias = tree.cuts;
  NETS.push_back(n);
}
} // namespace
int main() {
  loadTechnology();
  constexpr int nm = KS;
  assert(rule::facingEnds(0, 0));
  assert(rule::facingEnds(19 * nm, 0));
  assert(!rule::facingEnds(20 * nm, 0));
  assert(!rule::facingEnds(-1, 0));
  assert(!rule::cutConflict(0, 0, 36 * nm));
  assert(rule::cutConflict(0, 0, 35 * nm));
  assert(rule::cutConflict(2, 48 * nm, 36 * nm)); // V3 diagonal
  assert(rule::cutConflict(3, 48 * nm, 48 * nm)); // V4 diagonal
  assert(!rule::cutConflict(4, 64 * nm, 48 * nm));
  assert(rule::cutConflict(4, 0, 48 * nm));
  assert(!rule::cutConflict(5, 64 * nm, 64 * nm));
  DIEX = DIEY = 1024 * nm;
  for (int l = 0; l < NL; ++l) {
    TIX[l].assign(DIEX + 1, -1);
    for (int k = 0; k < 20; ++k) {
      int tr = (45 + 36 * k) * nm;
      TIX[l][tr] = k;
      TRK[l].push_back(tr);
    }
    LI[l].tn = 20;
    LI[l].tp = 36 * nm;
    OCC[l].init(l, DIEX);
    CUT[l].init(l);
  }
  int tr = TRK[0][2];
  auto first = direct(tr, 100 * nm, 200 * nm), second = direct(tr, 300 * nm, 400 * nm);
  addNet(first);
  addNet(second);
  snapshotFixed();
  prepareBoard();
  Patch candidate{{0, first}};
  assert(legalize({}, candidate));
  auto original = layouts[0];
  candidate[0].runs[0].b = 250 * nm; // 22 nm edge gap, below R1
  assert(!legalize({}, candidate));
  assert(layouts[0].runs[0].b == original.runs[0].b);
  candidate[0] = first;
  candidate[0].cuts.pop_back();
  assert(!legalize({}, candidate));
  candidate[0] = first;
  candidate[0].pins[0].y -= nm; // outside the LEF access list
  assert(!legalize({}, candidate));
  candidate[0] = first;
  candidate[0].runs[0].t += nm;
  assert(!legalize({}, candidate));
  // The opposing face on the adjacent track forces a positive overlap.
  int hi = first.runs[0].b + LI[0].pad;
  OCC[0].add(TRK[0][3], hi + nm, hi + 90 * nm, -2);
  candidate[0] = first;
  assert(legalize({}, candidate));
  assert(candidate[0].runs[0].b + LI[0].pad > hi + nm);
  // Add a via-only landing. R3 must stretch it on the M3 track and keep connectivity.
  auto small = first;
  int m3 = TRK[1][3];
  small.cuts.push_back({1, tr, m3});
  candidate[0] = small;
  assert(legalize({}, candidate));
  auto landing = find_if(candidate[0].runs.begin(), candidate[0].runs.end(), [](auto s) { return s.L == 1; });
  assert(landing != candidate[0].runs.end() && landing->b - landing->a + 2 * LI[1].pad >= 37 * nm);
  // Both edits claim the same track position. A private sibling's geometry
  // must block the second proposal before either is published.
  Patch other{{1, second}};
  other[1].runs[0].a = 195 * nm;
  candidate[0] = first;
  assert(!legalize(other, candidate));
  // Replacing an owner must preserve its bare via pad in the private view.
  Tree bare;
  bare.cuts.push_back({1, tr, m3});
  Patch invisible{{1, bare}}, none;
  View bareView{none, invisible};
  auto occupied = nearby(bareView, 1, m3, tr - 1, tr + 1);
  assert(any_of(occupied.begin(), occupied.end(),
                [&](Iv iv) { return iv.net == 1 && iv.lo <= tr && iv.hi >= tr; }));
  // Same-net unequal cuts separated by 35 nm also fail.
  candidate[0] = first;
  candidate[0].cuts.push_back({0, tr, 135 * nm});
  assert(!legalize({}, candidate));
  // A fixed PG spacing envelope on a neighboring track excludes metal on
  // that track but has no physical end to which a diagonal corner can face.
  int adjacent = TRK[0][8], witnessTrack = TRK[0][9];
  OCC[0].add(adjacent, 400 * nm, 500 * nm, -2, false);
  assert(!OCC[0].isFree(adjacent, 493 * nm, 530 * nm, 0));
  Tree tip;
  tip.runs.push_back({0, witnessTrack, 509 * nm + LI[0].pad, 600 * nm - LI[0].pad});
  View exposed{none, none};
  assert(physicalErrors(0, tip, exposed).empty());
  OCC[0].del(adjacent, 400 * nm, 500 * nm, -2);
  OCC[0].add(adjacent, 400 * nm, 500 * nm, -2, true);
  assert(!physicalErrors(0, tip, exposed).empty());
  cout << "ASAP7 rule, topology, and transaction checks passed\n";
}
