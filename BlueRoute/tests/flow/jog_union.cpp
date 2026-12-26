// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/constructor.hpp"
#include "brx/io/reader.hpp"
#include "brx/io/technology.hpp"
#include "brx/physical.hpp"
#include "brx/polygon_fit.hpp"
#include <cassert>

// Same-net wrong-way jog wires as metal.
//  1. Construction: a pattern-search path whose jog lands 30 nm from a jog
//     the net already has would merge with it into 100 nm wide metal2
//     (Nangate45 wide metal from 90 nm). The plain commit of that search
//     result shows the wide union; Router::tryPlans must not commit it.
//  3. With a first wider PRL row of 270 nm, two jogs 100 nm apart (pads
//     overlap) leave a 30 nm slot: refused.
//  4. Same LEF: four jogs 70 nm apart chain into 280 nm wide metal while
//     every pair is narrow: refused; a staggered set without a wide strip
//     passes.
using namespace brx;
static int T0 = 20;
static int tr(int i) { return TRK[0][T0 + i]; }
static int nm(int v) { return v * 2 * KS; } // nm -> construction units at 2000 DBU/um

static Req request(Router &R, int t0, int a0, int x, int y) {
  // from layer 0 (track t0, along a0) to the layer-1 point (x, y)
  Req r{};
  r.net = 0, r.L0 = 0, r.t0 = t0, r.a0 = a0, r.kind = 0, r.Lt = 1;
  bool v0 = LI[0].vert, v1 = LI[1].vert;
  r.sx = v0 ? t0 : a0, r.sy = v0 ? a0 : t0, r.ex = x, r.ey = y;
  r.tt = TRK[1][trackIdx(1, trackCeil(1, v1 ? x : y))];
  r.at = v1 ? y : x;
  (v1 ? r.ex : r.ey) = r.tt;
  r.W = 4000 * KS;
  R.setWindow(r, 6000);
  return r;
}

static void construction() {
  for (int l = 0; l < NL; ++l) {
    OCC[l].init(l, DIEX);
    CUT[l].init(l);
  }
  NETS.assign(1, Net{});
  pinGeometry.assign(1, {});
  NETS[0].name = "n";
  indexAccess();
  // only tr(1) -> tr(2) is open beyond along 4940 DBU
  for (int i : {-3, -2, -1, 3, 4, 5})
    OCC[0].add(tr(i), 0, DIEX, -2);
  OCC[0].add(tr(0), 0, DIEX, -2);
  OCC[0].add(tr(1), 4940 * KS, DIEX, -2);
  Net &N = NETS[0];
  const Jog seed{0, 4750 * KS, tr(1), tr(2)}; // the net's first branch
  auto plant = [&] {
    N = Net{};
    N.name = "n";
    N.segs = {{0, tr(2), seed.a, 9000 * KS}};
    N.wjogs = {seed};
    N.wjogAt = {0};
    OCC[0].add(tr(2), seed.a - LI[0].pad, 9000 * KS + LI[0].pad, 0);
  };
  bool v0 = LI[0].vert;
  int tx = tr(2), ay = 9000 * KS;
  Router R;
  plant();
  {
    // the search result alone, committed as the base did
    Req r = request(R, tr(1), 2000 * KS, v0 ? tx : ay, v0 ? ay : tx);
    const auto &plans = layerPlans(r.L0, r.kind, r.Lt, llabs(r.sx - r.ex) + llabs(r.sy - r.ey));
    bool found = false;
    for (auto &plan : plans)
      if (int(plan.size()) - 1 <= 2 && R.S.run(r, plan, 400000, Searcher::newQuery())) {
        size_t ns = N.segs.size(), nv = N.vias.size();
        R.commitPath(N, 0, r, plan, R.S.t);
        found = N.wjogs.size() > 1;
        if (found) {
          int d = abs(N.wjogs.back().a - seed.a) / KS;
          printf("search jog at %d DBU, %d DBU from the first branch's: union clear %d\n", N.wjogs.back().a / KS, d,
                 jogWiresClear(N.wjogs));
          assert(!jogWiresClear(N.wjogs)); // the case the commit check exists for
        }
        R.undoTo(N, 0, ns, nv);
        break;
      }
    assert(found);
  }
  N.wjogs = {seed};
  N.wjogAt = {0};
  Req r = request(R, tr(1), 2000 * KS, v0 ? tx : ay, v0 ? ay : tx);
  bool ok = R.tryPlans(N, 0, r, 6, 400000, 2);
  printf("tryPlans: ok %d, %zu jogs, union clear %d\n", ok, N.wjogs.size(), jogWiresClear(N.wjogs));
  assert(jogWiresClear(N.wjogs));
}

static void wideRow270() {
  for (int l = 0; l < NL; ++l) {
    OCC[l].init(l, DIEX);
    CUT[l].init(l);
  }
  // the stock metal2 table without its 90 nm row
  int keep = 0;
  for (int i = 0; i < rule::prlRows[0]; ++i)
    if (rule::prlWidth[0][i] != nm(90)/KS) {
      rule::prlWidth[0][keep] = rule::prlWidth[0][i];
      rule::prlSpacing[0][keep++] = rule::prlSpacing[0][i];
    }
  rule::prlRows[0] = keep;
  assert(rule::wideMetal(0) == nm(270) / KS);
  auto jog = [](int a) { return Jog{0, nm(a), tr(0), tr(2)}; };
  // 3: centres 100 nm apart, 30 nm slot
  assert(!jogWiresClear({jog(2500), jog(2600)}));
  assert(jogWiresClear({jog(2500), jog(2640)})); // 70 nm slot: the spacing
  // 4: a chain 70 nm apart reaches 280 nm
  assert(!jogWiresClear({jog(2500), jog(2570), jog(2640), jog(2710)}));
  assert(jogWiresClear({jog(2500), jog(2570), jog(2640)})); // 210 nm
  // staggered: the same four centres on alternating strips, no wide strip
  vector<Jog> stag{{0, nm(2500), tr(0), tr(1)}, {0, nm(2570), tr(1), tr(2)}, {0, nm(2640), tr(0), tr(1)},
                   {0, nm(2710), tr(1), tr(2)}};
  assert(jogWiresClear(stag));
  // jogPadsClear on a tree with the chain refuses it too
  Tree t;
  t.runs = {{0, tr(0), nm(2000), nm(2500)}, {0, tr(2), nm(2710), nm(3200)}};
  t.jogs = {jog(2500), jog(2570), jog(2640), jog(2710)};
  static const Patch none;
  View v{none, none};
  assert(!jogPadsClear(0, t, v));
  printf("270 nm row: 30 nm slot, 280 nm chain refused; staggered control passes\n");
}

// 2. A default width that is no whole number of DEF units on each side
//    (WIDTH 0.069 um at 1000 DEF units/um, OpenDB 2000): a jog would be
//    written 2 x 34 = 68 nm, under WIDTH. The layer takes no wrong-way jogs,
//    so no jog of any kind (essential or redundant) goes out undersized. The
//    stock LEF at the same units keeps them.
static int width(const char *lef, bool exact) {
  brx::io::dbuPerMicron = 1000;
  brx::io::Library lib;
  brx::io::readLef(lef, lib);
  brx::io::buildTechnology(lib, "");
  printf("%s: metal2 width %d DEF units, exact %d, wrong-way jogs %d\n", lef, 2 * rule::halfWidth[0],
         rule::exactWidth[0], rule::wrongWayJogs[0]);
  assert(rule::exactWidth[0] == exact && rule::wrongWayJogs[0] == exact);
  return 0;
}

int main(int argc, char **argv) {
  if (argc == 3)
    return width(argv[1], string(argv[2]) == "exact");
  const char *dir = getenv("NG45_LEF_DIR");
  if (!dir || !*dir)
    throw runtime_error("set NG45_LEF_DIR to the Nangate45 platform LEF directory");
  brx::io::dbuPerMicron = 2000;
  brx::io::Library lib;
  brx::io::readLef(string(dir) + "/NangateOpenCellLibrary.tech.lef", lib);
  brx::io::buildTechnology(lib, "");
  assert(rule::wrongWayJogs[0] && rule::jogWidth[0] == 140 && rule::wideMetal(0) == 180);
  DIEX = DIEY = 12000 * KS;
  for (int l = 0; l < NL; ++l) {
    TIX[l].assign(DIEX + 1, -1);
    LI[l].tp = rule::pitch[l] * KS;
    for (int t = (l == 0 ? 190 : 140) * KS; t < DIEX; t += LI[l].tp) {
      TIX[l][t] = TRK[l].size();
      TRK[l].push_back(t);
    }
    LI[l].tn = TRK[l].size();
  }
  construction();
  wideRow270();
}
