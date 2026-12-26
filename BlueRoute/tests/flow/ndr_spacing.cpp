// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "../technology.hpp"
#include "brx/constructor.hpp"
#include "brx/physical.hpp"
#include "brx/refinement.hpp"
#include <cassert>

// A halo retry must not buy a join with an NDR net's spacing (review
// B). A real NDR wire runs on track col+3; its halo (claimed by releaseNet
// from that wire) covers col+2 and col+4. Two ports of another net on col
// are walled in so that their only path runs along col+2, one pitch from the
// NDR wire. Whatever the bridges do, the NDR wire keeps two pitches less a
// width of clearance from every other net's metal on its layer.
using namespace brx;
void testFinalAuditAndPublish() {
  const int l = 0;
  // Reuse the track grid with fresh occupancy and two overlapping halo owners.
  const int a = 600 * KS, b = 900 * KS;
  const int old = TRK[l][5], other = TRK[l][7], moved = TRK[l][2];
  NETS.resize(3);
  for (Net &n : NETS) n = Net{};
  pinGeometry.assign(3, {});
  for (int j = 0; j < NL; ++j) {
    OCC[j].init(j, DIEX);
    CUT[j].init(j);
  }
  snapshotFixed();
  anyNdr = true;
  ndrClass = {0, 0, -1};
  ndrSpacing.assign(1, {});
  ndrSpacing[0][l] = 2 * LI[l].tp - 2 * LI[l].ext;
  NETS[0].name = "clock";
  NETS[0].segs = {{l, old, a, b}};
  NETS[1].segs = {{l, other, a, b}};
  prepareBoard();
  auto ownsHalo = [&](int id, int track) {
    for (auto iv : OCC[l].bin(trackIdx(l, track), OCC[l].bi(a)))
      if (iv.hard && iv.net == haloOwner(id) && iv.lo <= a && iv.hi >= a) return true;
    return false;
  };
  assert(ownsHalo(0, TRK[l][6]) && ownsHalo(1, TRK[l][6]));
  Tree shifted = layouts[0];
  shifted.runs = {{l, moved, a, b}};
  publish({{0, shifted}});
  assert(!ownsHalo(0, TRK[l][6]) && ownsHalo(1, TRK[l][6]) && ownsHalo(0, TRK[l][3]));
  assert(ndrAudit("clean", true, true) == 0);
  // A malformed committed edit bypasses the search's legality checks.
  Tree intruder;
  intruder.runs = {{l, TRK[l][3], a, b}};
  publish({{2, intruder}});
  bool caught = false;
  try { ndrAudit("final", true, true); }
  catch (const runtime_error &e) { caught = string(e.what()).find("clock " + LI[l].name + " track ") != string::npos; }
  assert(caught);
  exportBoard();
  caught = false;
  try { auditLayout(true); }
  catch (const runtime_error &e) { caught = string(e.what()).find("refine NDR spacing break on clock") != string::npos; }
  assert(caught);
  ndrTapers.resize(3);
  ndrTapers[0].push_back({l, moved, moved, a - LI[l].pad, b + LI[l].pad});
  assert(ndrAudit("taper", false, true) == 0);
}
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
  const int L = 3, col = TRK[L][TRK[L].size() / 2], side = trackStep(L, col, 2), wire = trackStep(L, col, 3);
  const int near = 400 * KS, far = 1200 * KS, gap = 160 * KS, wall = 300 * KS;
  auto rect = [](int l, int t, int a) {
    int x = LI[l].vert ? a / KS : t / KS, y = LI[l].vert ? t / KS : a / KS;
    return Rectangle{l + 1, x - 9, y - 9, x + 9, y + 9};
  };
  pinGeometry.resize(2);
  Net n{};
  n.name = "trapped";
  for (int a : {near, far}) {
    Term port;
    port.ioL = L, port.iot = col, port.ioa = a;
    pinGeometry[0].push_back({rect(L, col, a), int(n.terms.size())});
    n.terms.push_back(port);
  }
  n.opens = 1;
  NETS.push_back(n);
  // the NDR net: a physical wire along col+2 between two ports, its halo
  // claimed from that wire
  Net ndr{};
  ndr.name = "ndr";
  ndr.ndr = ndr.halo = ndr.crit = true;
  for (int a : {near - wall, far + wall}) {
    Term port;
    port.ioL = L, port.iot = wire, port.ioa = a;
    port.chosen = 0;
    pinGeometry[1].push_back({rect(L, wire, a), int(ndr.terms.size())});
    ndr.terms.push_back(port);
  }
  ndr.segs = {{L, wire, near - wall, far + wall}};
  OCC[L].add(wire, near - wall - LI[L].pad, far + wall + LI[L].pad, 1);
  NETS.push_back(ndr);
  Router router;
  router.releaseNet(1);
  assert(!NETS[1].haloIv.empty());
  // walls: the ports' own track between and beyond them, the tracks on the
  // other side, every layer below and two above near the ports, and the
  // crossings above except between col and col+1
  const int P = LI[L].pad;
  OCC[L].add(col, near + gap, far - gap, -2);
  OCC[L].add(col, near - wall, near - gap, -2);
  OCC[L].add(col, far + gap, far + wall, -2);
  for (int d : {-1, -2, -3, 1})
    OCC[L].add(trackStep(L, col, d), near - wall, far + wall, -2);
  for (int l : {L - 1, L + 1})
    for (int t = trackCeil(l, near - wall); onTrack(l, t) && t <= far + wall; t = trackStep(l, t, 1)) {
      if (l == L + 1 && ((t > near - gap && t < near + gap) || (t > far - gap && t < far + gap))) {
        OCC[l].add(t, col - wall, col - P - LI[l].S, -2);
        OCC[l].add(t, side + P + LI[l].S, wire + wall, -2);
      } else
        OCC[l].add(t, col - wall, wire + wall, -2);
    }
  for (int l = L + 2; l < NL; ++l)
    for (int t = trackCeil(l, col - wall); onTrack(l, t) && t <= wire + wall; t = trackStep(l, t, 1))
      OCC[l].add(t, near - wall, far + wall, -2);
  assert(!terminalsJoined(0, NETS[0]));
  bool joined = joinComponents(0, true);
  // achieved clearance from the NDR wire to the other net's metal on its
  // layer, where their spans face each other (DBU)
  int clearance = INT_MAX;
  const Seg w = NETS[1].segs.front();
  auto face = [&](int t, int a, int b) {
    if (a <= w.b && b >= w.a)
      clearance = min(clearance, (abs(t - w.t) - 2 * rule::halfWidth[L] * KS) / KS);
  };
  for (auto s : NETS[0].segs)
    if (s.L == L)
      face(s.t, s.a - P, s.b + P);
  for (auto v : NETS[0].vias)
    if (v.k == L || v.k == L + 1)
      face(LI[L].vert ? v.x : v.y, (LI[L].vert ? v.y : v.x) - P, (LI[L].vert ? v.y : v.x) + P);
  const int required = (2 * LI[L].tp - 2 * rule::halfWidth[L] * KS) / KS;
  if (clearance < required) {
    cerr << "FAILED: a bridge runs " << clearance << " DBU from an NDR wire (its halo keeps " << required << ")\n";
    return 1;
  }
  testFinalAuditAndPublish();
  cout << "the NDR wire keeps its clearance (" << (clearance == INT_MAX ? string("no facing metal") : to_string(clearance) + " DBU")
       << ", joined " << joined << ")\n";
}
