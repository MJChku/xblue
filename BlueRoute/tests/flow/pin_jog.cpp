// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/constructor.hpp"
#include "brx/interval_bridge.hpp"
#include "brx/io/reader.hpp"
#include "brx/io/technology.hpp"
#include "brx/physical.hpp"
#include <cassert>

// The g1665/g1712 contact in the Nangate45 L4S0 layout, translated to a
// small board. The two possible M3 rows lie on opposite sides of the only
// legal end position. A half-pitch M2 jog joins the neighbour's pins while
// making room for both the victim's metal and its initially blocked V2.
int main() {
  const char *dir = getenv("NG45_LEF_DIR");
  if (!dir || !*dir)
    throw runtime_error("set NG45_LEF_DIR to the Nangate45 platform LEF directory");
  string lef = string(dir)
               + "/NangateOpenCellLibrary.tech.lef";
  brx::io::dbuPerMicron = 2000;
  brx::io::Library lib;
  brx::io::readLef(lef, lib);
  brx::io::buildTechnology(lib, "");
  DIEX = DIEY = 12000 * KS;
  for (int l = 0; l < NL; ++l) {
    TIX[l].assign(DIEX + 1, -1);
    LI[l].tp = rule::pitch[l] * KS;
    int origin = l == 0 ? 130 : l == 1 ? 180 : 0;
    for (int tr = origin * KS; tr < DIEX; tr += LI[l].tp) {
      TIX[l][tr] = TRK[l].size();
      TRK[l].push_back(tr);
    }
    LI[l].tn = TRK[l].size();
    OCC[l].init(l, DIEX);
    CUT[l].init(l);
  }
  NETS.resize(2);
  pinGeometry.resize(2);
  auto &owner = NETS[1];
  NETS[0].name = "pin";
  owner.name = "facing";
  const int x1 = 3170 * KS, x2 = 3550 * KS, old = 2700 * KS, dest = 2980 * KS;
  owner.segs = {{0, x1, 430 * KS, old}, {1, old, x1, x2}, {0, x2, old, 3540 * KS}};
  owner.vias = {{1, x1, old}, {1, x2, old}};
  for (auto s : owner.segs)
    OCC[s.L].add(s.t, s.a - LI[s.L].pad, s.b + LI[s.L].pad, 1);
  for (auto v : owner.vias)
    CUT[v.k].add(v.x, v.y, 1);
  for (auto [x, y] : {pair{x1, 430 * KS}, pair{x2, 3540 * KS}}) {
    Term pin;
    pin.ioL = 0;
    pin.iot = x;
    pin.ioa = y;
    pin.chosen = 0;
    pinGeometry[1].push_back({{1, y / KS - 10, x / KS - 10, y / KS + 10, x / KS + 10},
                              int(owner.terms.size())});
    owner.terms.push_back(pin);
  }
  const int end = 2560 * KS - LI[0].S - LI[0].pad;
  OCC[0].add(x2, end - 300 * KS, end, -2);
  const Seg need{0, x1, dest, 3540 * KS};
  auto available = [&] {
    return OCC[0].isFree(x1, need.a - LI[0].pad, need.b + LI[0].pad, 0) && CUT[1].check(x1, dest, 0) >= 0;
  };
  assert(!available() && CUT[1].check(x1, dest, 0) < 0);
  owner.ndr = true;
  assert(!jogFacingEnd(0, need, available));
  owner.ndr = false;
  bool tried = false;
  assert(!jogFacingEnd(0, need, [&] {
    tried = true;
    return false;
  }));
  assert(tried && !available() && owner.wjogs.empty() && owner.segs.size() == 3 && owner.vias.size() == 2);
  assert(CUT[1].check(x1, old, 1) == 1 && CUT[1].check(x2, old, 1) == 1);
  assert(jogFacingEnd(0, need, available));
  assert(owner.wjogs.size() == 1 && !onTrack(1, owner.wjogs[0].a));
  assert(terminalsJoined(1, owner) && floatingConductors(1, owner) == 0);
}
