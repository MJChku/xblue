// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/io/board_input.hpp"
#include "brx/occupancy.hpp"
#include "brx/refinement.hpp"
#include <cassert>
using namespace brx::io;
namespace {
bool has(const vector<Shape> &shapes, string layer, int x1, int y1, int x2, int y2) {
  return any_of(shapes.begin(), shapes.end(), [&](const Shape &s) {
    return s.layer == layer && tie(s.x1, s.y1, s.x2, s.y2) == tie(x1, y1, x2, y2);
  });
}
vector<Shape> fixedCuts(const Design &d) {
  vector<Shape> cuts;
  for (auto run : d.fixedCuts)
    for (int i = 0; i < run.count; ++i) {
      cuts.push_back(run.first);
      auto &s = run.first;
      s.x1 += run.step.x, s.x2 += run.step.x, s.y1 += run.step.y, s.y2 += run.step.y;
    }
  return cuts;
}
void orientations() {
  const Shape base{"M2", 1, 3, 5, 7};
  for (const auto &[orient, x, y, dx, dy] : vector<tuple<string, int, int, int, int>>{{"N", 1, 3, 4, 4},
                                                                                      {"S", 15, 33, 4, 4},
                                                                                      {"FN", 15, 3, 4, 4},
                                                                                      {"FS", 1, 33, 4, 4},
                                                                                      {"E", 3, 15, 4, 4},
                                                                                      {"W", 33, 1, 4, 4},
                                                                                      {"FE", 33, 15, 4, 4},
                                                                                      {"FW", 3, 1, 4, 4}}) {
    const auto s = place(base, orient, {100, 200}, 20, 40);
    assert(has({s}, "M2", x + 100, y + 200, x + dx + 100, y + dy + 200));
  }
}
void macroOrigin(Library &lib) {
  readLef("tests/io/origin.lef", lib);
  const auto &m = lib.masters.at("origin_test");
  auto d = readDef("tests/io/origin.def", lib);
  // Independent OpenDB getITerm().getBBox() on the eight placed instances.
  const vector<array<int, 4>> expected{
      {1129, 1115, 1165, 1133}, {1103, 1297, 1139, 1315}, {1129, 1297, 1165, 1315}, {1103, 1115, 1139, 1133},
      {1115, 1103, 1133, 1139}, {1297, 1129, 1315, 1165}, {1297, 1103, 1315, 1139}, {1115, 1129, 1133, 1165}};
  assert(d.cells.size() == expected.size());
  for (size_t i = 0; i < d.cells.size(); ++i) {
    const auto &c = d.cells[i];
    const auto b = expected[i];
    auto s = place(m.pin("P").shapes.at(0), c.orient, c.at, m.width, m.height);
    assert(has({s}, "M2", b[0], b[1], b[2], b[3]));
  }
}
void importedObstacles() {
  assert(!OCC[2].isFree(2508 * KS, 1900 * KS, 1910 * KS, 0)); // wide PG stripe
  assert(!OCC[1].isFree(2997 * KS, 3000 * KS, 3050 * KS, 0)); // M3 routing blockage
  assert(!OCC[3].isFree(1932 * KS, 3160 * KS, 3170 * KS, 0)); // metal fill
  assert(CUT[1].check(2773 * KS, 2889 * KS, 0) == -1);        // DEF V2 blockage on M3 track
  assert(CUT[0].check(3087 * KS, 2460 * KS, 0) == -1);        // generated special via or M1 enclosure
  assert(OCC[2].isFree(732 * KS, 450 * KS, 500 * KS, 0));
}
} // namespace
int main(int argc, char **argv) {
  assert(argc == 2);
  orientations();
  const string cells = "tests/io/cells.lef", path = "tests/io/placed.def";
  Library lib;
  readLef(argv[1], lib);
  readLef(cells, lib);
  validateTech(lib);
  macroOrigin(lib);
  assert(lib.layers.at("M4").pitch == 48 && lib.layers.at("V4").type == "CUT");
  const auto &m = lib.masters.at("io_test");
  assert(m.width == 108 && m.height == 270 && m.obs.size() == 1);
  const auto &shapes = m.pin("P").shapes;
  assert(shapes.size() == 2 && has(shapes, "M1", 36, 18, 54, 171) && has(shapes, "M1", 36, 171, 72, 189));
  Design d = readDef(path, lib);
  assert(d.gcellPitch[0] == 570 && d.gcellPitch[1] == 600 && d.gcellOrigin[1] == 12 && d.nets.size() == 1 &&
         d.specialNets.count("VDD"));
  assert(d.nets[0].terms[1].first == "u[1]" && d.cells[1].name == "u[1]");
  assert(d.text.substr(d.nets[0].semicolon, 10) == ";\nEND NETS");
  assert(d.rules.at("clocks").empty() && !d.rules.at("power").empty());
  assert(has(d.ports[0].shapes, "M4", 1488, 2496, 1584, 2520));
  assert(has(d.ports[0].shapes, "M4", 2404, 2508, 2500, 2532));
  assert(has(d.fixed, "M4", 1500, 2448, 2712, 2568)); // no implicit end extension
  assert(has(fixedCuts(d), "V4", 2784, 2496, 2808, 2520)); // second via in array
  assert(has(d.fixed, "M3", 2986, 2948, 3026, 3162));
  const auto &v = d.vias.at("pair12");
  assert(v.size() == 4 && has(v, "V1", -24, -4, -6, 14) && has(v, "V1", 12, -4, 30, 14));
  assert(has(v, "M1", -23, -6, 31, 16) && has(v, "M2", -29, -5, 35, 13));
  assert(has(fixedCuts(d), "V1", 2446, 3056, 2464, 3074));
  auto doc = load({argv[1], cells}, path);
  assert(doc.text == d.text && doc.ends == vector<size_t>{d.nets[0].semicolon});
  assert(NETS.size() == 1 && !NETS[0].terms[0].acc.empty() && !NETS[0].terms[1].acc.empty());
  // Multiple owners can project near the beginning of a long PG reservation.
  // A scan at its far end must still see the stripe.
  auto &pg = OCC[2];
  int row = 2508 * KS;
  pg.add(row, 1750 * KS, 1790 * KS, 10);
  pg.add(row, 1890 * KS, 1930 * KS, 11);
  assert(!pg.isFree(row, 2460 * KS, 2470 * KS, 0));
  int low, high;
  assert(pg.reach(row, 3100 * KS, 0, 0, 0, 3990 * KS, low, high) && low >= 2712 * KS);
  importedObstacles();
  brx::prepareBoard();
  importedObstacles();
  cout << "native reader geometry and fixed occupancy passed\n";
}
