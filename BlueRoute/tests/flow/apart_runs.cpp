// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "../technology.hpp"
#include "brx/constructor.hpp"
#include "brx/physical.hpp"
#include <cassert>

// ng45 L2S0 net1560: a failed bridge roots the tree at the driver's
// component, a bare cell pin, while all wire joins the two other pins. A
// repair must not attach those pins to their own wire (it counted the net
// closed with the driver apart): that wire is apart from the tree. A tree
// holding a port or macro pin, or a component of only such pins, joins its
// metal at the landings attached after construction: nothing is apart.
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
  const int L = 3, t = TRK[L][TRK[L].size() / 2], a = 300 * KS, b = 600 * KS, far = 1300 * KS;
  Net n{};
  pinGeometry.resize(1);
  for (int at : {a, b, far}) {
    int x = LI[L].vert ? at / KS : t / KS, y = LI[L].vert ? t / KS : at / KS; // emission axes
    pinGeometry[0].push_back({{L + 1, x - 9, y - 9, x + 9, y + 9}, int(n.terms.size())});
    n.terms.emplace_back();
  }
  n.segs = {{L, t, a, b}};
  NETS.push_back(n);
  auto &net = NETS[0];
  auto groups = terminalGroups(0, net);
  assert(groups[0] == groups[1] && groups[0] != groups[2]);
  // the driver's bare pin is the tree: the joined pins' wire is apart
  auto apart = apartRuns(0, net, {0, 0, 1});
  if (apart != vector<array<int, 4>>{{L, t, a, b}}) {
    cerr << "FAILED: the wire of the component apart from the tree is still a repair target\n";
    return 1;
  }
  // the wire belongs to the tree: nothing apart
  assert(apartRuns(0, net, {1, 0, 0}).empty());
  // a macro pin in the tree, or only macro pins apart: nothing apart
  net.terms[2].macroPort = true;
  assert(apartRuns(0, net, {0, 0, 1}).empty());
  net.terms[2].macroPort = false;
  net.terms[0].macroPort = net.terms[1].macroPort = true;
  assert(apartRuns(0, net, {0, 0, 1}).empty());
  // A bare routing-layer macro pin can still meet a minimum-area extension.
  // A pin with metal only on M1 needs an actual V1, even if M2 crosses it.
  assert(uncontactedPins(0, net).empty());
  auto &pin = pinGeometry[0].back().rect;
  pin.layer = 0;
  assert(uncontactedPins(0, net) == vector<int>{2});
  net.vias.push_back({0, (pin.y1 + 9) * KS, (pin.x1 + 9) * KS});
  assert(uncontactedPins(0, net).empty());
  cout << "a repair attaches to the tree, not to a component apart from it\n";
}
