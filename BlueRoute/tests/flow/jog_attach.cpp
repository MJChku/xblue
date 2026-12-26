// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/io/reader.hpp"
#include "brx/io/technology.hpp"
#include "brx/constructor.hpp"
#include "brx/physical.hpp"
#include "brx/pipeline.hpp"
#include <cassert>
#include <fstream>
#include <sstream>

// Jogs go out as default-width wires between their own attachment points,
// because OpenROAD extraction drops RECT patches and joins a wire to a run
// or via only through its end points (tmg_conn). Nangate45, constructed
// nets (output axes: metal2 runs along x on tracks y).
//
//   jog_attach DEF        DEF units 2000: the cases below, and DEF (nets
//                         that must extract with no island; see
//                         tests/rcx/jog_attach.sh)
//   jog_attach def1000    DEF units 1000 (OpenDB keeps 2000): exact width
//   jog_attach grow DIR   via2_5 landing wider on metal2 (LEF variant in
//                         DIR): fill grows a jog rectangle along the track
//   jog_attach w075 DIR   metal2 WIDTH 0.075 um at DEF units 1000: a
//                         default wire is 150 OpenDB units, no whole number
//                         of DEF units; LEF variant written to DIR
//
// 1. A wide pin jog (merged pieces): its wire runs through the pin cut, not
//    through the middle of the merged rectangle (there it met the cut's
//    landing only along an edge, and extraction split the net).
//    Nor through the middle of a rectangle fill has grown.
// 2. Two routed jogs between the same two runs (a loop), each at its own
//    coordinate.
// 3. The audit joins a jog wire only through its end points: one whose
//    track end misses the run is open, though its rectangle overlaps it.
// 4. No jog wire that would leave its rectangle at OpenDB precision; the
//    audit then refuses the RECT-only connection, also when another
//    terminal of the net is open (BRX_KEEPOPEN).
// 5. Two pin cuts sharing one jog span: one wire per pin cut.
namespace {
int gridDown(int v) { return v / 10 * 10; }
void board(int span) {
  DIEX = DIEY = span * KS;
  for (int l = 0; l < NL; ++l) {
    TIX[l].assign(DIEX + 1, -1);
    LI[l].tp = rule::pitch[l] * KS;
    for (int tr = rule::pitch[l] / 2 * KS; tr < DIEX; tr += LI[l].tp) {
      TIX[l][tr] = TRK[l].size();
      TRK[l].push_back(tr);
    }
    LI[l].tn = TRK[l].size();
    OCC[l].init(l, DIEX);
    CUT[l].init(l);
  }
}
// A metal1 pin under a via1 at output (x, y), as via1_4 lands on metal1.
void pin(Net &n, int id, int x, int y) {
  pinGeometry[id].push_back({{0, x - rule::lowerPad[0], y - rule::lowerCross[0], x + rule::lowerPad[0], y + rule::lowerCross[0]},
                             int(n.terms.size())});
  n.terms.push_back(Term{});
}
// Net with a wide pin jog: pin cut (cx, cy) half a pitch off track ty,
// (or off), `pieces` overlapping jog wires a wire width apart from cx on, and a run on
// ty from `start` to a second pin at cx + len.
Net pinJog(int id, int ty, int cx, int pieces, int start, int len, int off = rule::pitch[0] / 2) {
  Net n{};
  n.name = "pinjog" + to_string(id);
  int h = rule::halfWidth[0], cy = gridDown(ty + off);
  n.segs = {{0, ty * KS, start * KS, (cx + len) * KS}};
  n.vias = {{0, cy * KS, cx * KS}, {0, ty * KS, (cx + len) * KS}};
  for (int i = 0; i < pieces; ++i)
    n.jogs.push_back({0, cx + 2 * h * i, ty, cx + 2 * h * i, cy});
  pin(n, id, cx, cy);
  pin(n, id, cx + len, ty);
  return n;
}
bool hasWire(const Emission &e, Wire w) {
  for (auto v : e.jogWires)
    if (v.layer == w.layer && v.x1 == w.x1 && v.y1 == w.y1 && v.x2 == w.x2 && v.y2 == w.y2)
      return true;
  return false;
}
bool inside(const Emission &e) {
  for (auto w : e.jogWires) {
    int h = rule::halfWidth[w.layer];
    bool in = false;
    for (auto r : e.patches)
      in |= r.layer == w.layer && w.x1 - h >= r.x1 && w.x2 + h <= r.x2 && w.y1 - h >= r.y1 && w.y2 + h <= r.y2;
    // a jog rectangle a single wire covers exactly is not kept as a patch
    in |= e.patches.empty();
    if (!in)
      return false;
  }
  return true;
}
string pinText(const Net &n, int id) {
  string out;
  for (const auto &p : pinGeometry[id]) {
    // pins in DEF axes (routing ran transposed)
    auto r = p.rect;
    int x = (r.y1 + r.y2) / 2, y = (r.x1 + r.x2) / 2, dx = (r.y2 - r.y1) / 2, dy = (r.x2 - r.x1) / 2;
    out += "- " + n.name + "_" + to_string(p.terminal) + " + NET " + n.name + " + DIRECTION INOUT + USE SIGNAL\n  + LAYER metal1 ( " +
           to_string(-dx) + " " + to_string(-dy) + " ) ( " + to_string(dx) + " " + to_string(dy) + " ) + FIXED ( " +
           to_string(x) + " " + to_string(y) + " ) N ;\n";
  }
  return out;
}
void writeNets(const string &path, int span) {
  brx::io::Document doc;
  int count = 0;
  for (size_t i = 0; i < NETS.size(); ++i)
    count += pinGeometry[i].size();
  string text = "VERSION 5.8 ;\nDIVIDERCHAR \"/\" ;\nBUSBITCHARS \"[]\" ;\nDESIGN jog_attach ;\nUNITS DISTANCE MICRONS " +
                to_string(brx::io::dbuPerMicron) + " ;\nDIEAREA ( 0 0 ) ( " + to_string(span) + " " + to_string(span) +
                " ) ;\nPINS " + to_string(count) + " ;\n";
  for (size_t i = 0; i < NETS.size(); ++i)
    text += pinText(NETS[i], i);
  text += "END PINS\nNETS " + to_string(NETS.size()) + " ;\n";
  for (size_t i = 0; i < NETS.size(); ++i) {
    text += "- " + NETS[i].name;
    for (size_t u = 0; u < NETS[i].terms.size(); ++u)
      text += " ( PIN " + NETS[i].name + "_" + to_string(u) + " )";
    doc.ends.push_back(text.size());
    text += ";\n";
  }
  text += "END NETS\nEND DESIGN\n";
  doc.text = text;
  writeDef(doc, path);
}
void load(const string &lef, int dbu) {
  brx::io::dbuPerMicron = dbu;
  brx::io::Library lib;
  brx::io::readLef(lef, lib);
  brx::io::buildTechnology(lib, "");
}
} // namespace

int main(int argc, char **argv) {
  const char *dir = getenv("NG45_LEF_DIR");
  if (!dir || !*dir || argc < 2)
    throw runtime_error("usage: NG45_LEF_DIR=... jog_attach DEF | def1000 | w075 DIR");
  const string lef = string(dir) + "/NangateOpenCellLibrary.tech.lef", mode = argv[1];
  if (mode == "w075") {
    if (argc < 3)
      throw runtime_error("w075 needs a directory for the LEF variant");
    // metal2 WIDTH 0.075 um: 150 OpenDB units (DATABASE MICRONS 2000), 75 DEF units
    string text = brx::io::readText(lef);
    size_t layer = text.find("LAYER metal2"), width = text.find("WIDTH 0.07 ;", layer);
    assert(layer != string::npos && width != string::npos && width < text.find("END metal2", layer));
    text.replace(width, 12, "WIDTH 0.075 ;");
    string variant = string(argv[2]) + "/ng45_w075.tech.lef";
    ofstream(variant) << text;
    load(variant, 1000);
    assert(!rule::exactWidth[0] && rule::dbWidth[0] == 150 && rule::halfWidth[0] == 37);
    board(12000);
    NETS.resize(1);
    pinGeometry.resize(1);
    const int ty = TRK[0][10] / KS, cx = 3000;
    // the cut a pitch off (its landing would reach the run from half a pitch)
    NETS[0] = pinJog(0, ty, cx, 1, cx, 1200, rule::pitch[0]);
    auto e = emission(NETS[0], 0);
    assert(e.jogWires.empty() && e.patches.size() >= 1);
    assert(!terminalsJoined(0, NETS[0]) && rectDependent(0, NETS[0]));
    cout << "No default wire where its OpenDB width is no whole number of DEF units; the RECT-only jog is refused\n";
    // A third terminal, open, under BRX_KEEPOPEN: the RECT-only pair is still refused.
    pin(NETS[0], 0, 9000, TRK[0][20] / KS);
    assert(rectDependent(0, NETS[0]));
    setenv("BRX_KEEPOPEN", "1", 1);
    bool refused = false;
    try {
      auditLayout();
    } catch (const runtime_error &error) {
      refused = string(error.what()).find("RECT") != string::npos;
    }
    assert(refused);
    // the open terminal alone is reported and passes under BRX_KEEPOPEN
    NETS[0].terms.pop_back();
    pinGeometry[0].pop_back();
    pin(NETS[0], 0, cx + 1200 + 2000, ty);
    NETS[0].jogs.clear();
    NETS[0].vias[0] = {0, ty * KS, cx * KS};
    pinGeometry[0][0] = {{0, cx - rule::lowerPad[0], ty - rule::lowerCross[0], cx + rule::lowerPad[0], ty + rule::lowerCross[0]}, 0};
    assert(!terminalsJoined(0, NETS[0]) && !rectDependent(0, NETS[0]));
    auditLayout();
    cout << "BRX_KEEPOPEN: a RECT-only pair is refused even with another terminal open\n";
    return 0;
  }
  if (mode == "grow") {
    // via2_5 landing wider than the wire on metal2, and longer on metal3:
    // fill between it and a jog grows the jog's rectangle along the track
    string text = brx::io::readText(lef);
    size_t via = text.find("VIA via2_5 DEFAULT"), end = text.find("END via2_5", via);
    string block = text.substr(via, end - via);
    auto swap = [&](const string &a, const string &b) {
      size_t at = block.find(a);
      assert(at != string::npos);
      block.replace(at, a.size(), b);
    };
    swap("LAYER metal2 ;\n    RECT -0.035 -0.07 0.035 0.07 ;", "LAYER metal2 ;\n    RECT -0.045 -0.07 0.045 0.07 ;");
    swap("LAYER metal3 ;\n    RECT -0.07 -0.035 0.07 0.035 ;", "LAYER metal3 ;\n    RECT -0.1 -0.035 0.1 0.035 ;");
    text.replace(via, end - via, block);
    string variant = string(argv[2]) + "/ng45_grow.tech.lef";
    ofstream(variant) << text;
    load(variant, 2000);
    board(12000);
    NETS.resize(1);
    pinGeometry.resize(1);
    const int ty = TRK[0][10] / KS, cx = 3000, h = rule::halfWidth[0], cy = gridDown(ty + rule::pitch[0] / 2);
    int grown = 0;
    for (int d = 200; d <= 400; d += 10) {
      // a via2 on the run d past the jog
      NETS[0] = pinJog(0, ty, cx, 1, cx, 1200);
      NETS[0].vias.push_back({1, ty * KS, (cx + d) * KS});
      auto e = emission(NETS[0], 0);
      for (auto r : e.patches)
        grown += r.x1 == cx - h && r.x2 > cx + h && r.y1 == ty - h && r.y2 == cy + h;
      assert(e.jogWires.size() == 1 && hasWire(e, {0, cx, ty, cx, cy})); // inside the jog: cx +- h
      assert(terminalsJoined(0, NETS[0]) && floatingConductors(0, NETS[0]) == 0);
    }
    assert(grown > 0);
    cout << "A jog rectangle grown by fill keeps its wire through the pin cut\n";
    return 0;
  }
  const bool def1000 = mode == "def1000";
  load(lef, def1000 ? 1000 : 2000);
  assert(rule::exactWidth[0] && rule::dbWidth[0] == 140);
  const int unit = def1000 ? 1 : 2;
  board(12000 * unit);
  const int h = rule::halfWidth[0];
  NETS.clear();
  pinGeometry.assign(4, {});
  // 1. A wide pin jog: four pieces merged into one rectangle.
  const int ty = TRK[0][10] / KS, cx = 2000 * unit, cy = gridDown(ty + rule::pitch[0] / 2);
  NETS.push_back(pinJog(0, ty, cx, 4, cx, 1200 * unit));
  {
    auto e = emission(NETS[0], 0);
    assert(e.jogWires.size() == 1);
    assert(hasWire(e, {0, cx, ty, cx, cy})); // through the pin cut
    assert(inside(e));
    assert(terminalsJoined(0, NETS[0]) && floatingConductors(0, NETS[0]) == 0 && !rectDependent(0, NETS[0]));
  }
  cout << "A wide pin jog goes out as a wire through its pin cut\n";
  //    Nor through the middle of a rectangle fill has grown.
// 2. Two routed jogs between the same two runs.
  {
    Net n{};
    n.name = "loop";
    const int t1 = TRK[0][20], t2 = TRK[0][21], a0 = 2000 * unit * KS, a1 = 3600 * unit * KS;
    const int j1 = a0 + 400 * unit * KS, j2 = a0 + 1000 * unit * KS;
    n.segs = {{0, t1, a0, a1}, {0, t2, a0, a1}};
    n.wjogs = {{0, j1, t1, t2}, {0, j2, t1, t2}};
    n.vias = {{0, t1, a0}, {0, t2, a1}};
    pin(n, 1, a0 / KS, t1 / KS);
    pin(n, 1, a1 / KS, t2 / KS);
    NETS.push_back(n);
    auto e = emission(NETS[1], 1);
    assert(e.jogWires.size() == 2);
    assert(hasWire(e, {0, j1 / KS, t1 / KS, j1 / KS, t2 / KS}) && hasWire(e, {0, j2 / KS, t1 / KS, j2 / KS, t2 / KS}));
    assert(inside(e));
    assert(terminalsJoined(1, NETS[1]) && floatingConductors(1, NETS[1]) == 0);
  }
  cout << "Two routed jogs between the same runs: one wire each, at its coordinate\n";
  // 3. A pin jog whose track end misses the run (the run starts past the
  //    cut, its metal overlapping the jog wire's): open.
  {
    const int ty3 = TRK[0][30] / KS;
    // the run's centreline starts h past the jog wire, its metal overlaps it
    const int start = cx + (LI[0].pad - LI[0].ext) / KS + h;
    Net n = pinJog(2, ty3, cx, 4, start, 1200 * unit);
    NETS.push_back(n);
    auto e = emission(NETS[2], 2);
    assert(hasWire(e, {0, cx, ty3, cx, gridDown(ty3 + rule::pitch[0] / 2)}));
    assert(e.wires.size() == 1 && e.wires[0].x1 == cx + h && e.wires[0].x1 - h <= cx + h);
    assert(!terminalsJoined(2, NETS[2]) && rectDependent(2, NETS[2]));
  }
  cout << "A jog wire whose end misses the run joins nothing through overlap\n";
  // 4. Two pin cuts on one span (same off-track row, same track): the merged
  //    pieces keep one wire per pin cut, each to the track; one wire for
  //    both left the second pin on RECT metal only (refused, rc 1).
  {
    const int ty4 = TRK[0][40] / KS, cy4 = gridDown(ty4 + rule::pitch[0] / 2), cx2 = cx + 6 * h;
    Net n = pinJog(3, ty4, cx, 4, cx, 1200 * unit);
    n.name = "twocut";
    n.vias.push_back({0, cy4 * KS, cx2 * KS});
    pin(n, 3, cx2, cy4);
    NETS.push_back(n);
    auto e = emission(NETS[3], 3);
    assert(e.jogWires.size() == 2);
    assert(hasWire(e, {0, cx, ty4, cx, cy4}) && hasWire(e, {0, cx2, ty4, cx2, cy4}));
    assert(inside(e));
    assert(terminalsJoined(3, NETS[3]) && floatingConductors(3, NETS[3]) == 0 && !rectDependent(3, NETS[3]));
  }
  cout << "Two pin cuts sharing a jog span: one wire each, to the track\n";
  if (def1000) {
    cout << "DEF units 1000 under DATABASE MICRONS 2000: exact width, wires inside their rectangles\n";
    return 0;
  }
  // The DEF for extraction: the nets that must hold (1, 2 and 4).
  NETS.erase(NETS.begin() + 2);
  pinGeometry.erase(pinGeometry.begin() + 2);
  writeNets(mode, 12000 * unit);
  cout << "wrote " << mode << "\n";
  return 0;
}
