// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/io/board_input.hpp"
#include "brx/io/technology.hpp"
#include "brx/occupancy.hpp"
#include "brx/refinement.hpp"
#include <cassert>
#include <fstream>
#include <cstdio>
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
// Hit several grammar-verified block boundaries. A raw semicolon inside
// a comment shifts the guessed net breaks and exercises serial recovery.
void parallelRecords(const Library &lib) {
  const string path = "build/tmp/reader-chunks.def";
  constexpr int records = 5000, branches = 24000;
  {
    std::ofstream out(path);
    out << "DESIGN chunks ; UNITS DISTANCE MICRONS 1000 ; DIEAREA ( 0 0 ) ( 100 100 ) ;\n"
        << "COMPONENTS " << records << " ;\n";
    for (int i = 0; i < records; ++i)
      out << "- c" << i << " master + PLACED ( 0 0 ) N ;\n";
    out << "END COMPONENTS\nSPECIALNETS 1 ;\n- VDD + ROUTED M4 24 ( 0 0 ) ( 10 0 )\n";
    for (int i = 0; i < branches; ++i)
      out << " NEW M4 24 ( 0 " << i << " ) ( 10 * )\n";
    out << "; END SPECIALNETS\nNETS " << records << " ;\n";
    for (int i = 0; i < records; ++i) {
      if (i == 3)
        out << "# a ; inside a comment\n";
      out << "- n" << i << " ( c" << i << " P ) ;\n";
    }
    out << "END NETS\nEND DESIGN\n";
  }
  int threads = omp_get_max_threads();
  omp_set_num_threads(4);
  const Design d = readDef(path, lib);
  omp_set_num_threads(threads);
  std::remove(path.c_str());
  assert(d.fixed.size() == branches + 1 && d.cells.size() == records && d.nets.size() == records);
  for (int i = 0; i < branches; ++i) {
    const auto &s = d.fixed[i + 1];
    // Without SHAPE, drt extends each end by half the width.
    assert(s.layer == "M4" && s.x1 == -12 && s.x2 == 22 && s.y1 == i - 12 && s.y2 == i + 12);
  }
  for (int i = 0; i < records; ++i) {
    assert(d.cells[i].name == "c" + to_string(i) && d.nets[i].name == "n" + to_string(i));
    assert(d.nets[i].terms.at(0).first == d.cells[i].name && d.text.at(d.nets[i].semicolon) == ';');
  }
}
// A diagnostic after a chunk-parsed section reports the same line with one
// thread (serial lexer) and with four (verified chunks, then resumeAt).
// A quoted property and a net name each escape a physical newline (merge
// review 2).
void chunkedDiagnosticLine(const Library &lib) {
  const string path = "build/tmp/reader-diagnostic.def";
  constexpr int records = 4096;
  {
    std::ofstream out(path);
    out << "DESIGN lines ; UNITS DISTANCE MICRONS 1000 ; DIEAREA ( 0 0 ) ( 100 100 ) ;\n"
        << "NETS " << records << " ;\n";
    for (int i = 0; i < records; ++i)
      out << "- n" << i << (i == 3 ? " + PROPERTY memo \"a\\\nb\"" : i == 5 ? "\\\nx" : "") << " ;\n";
    out << "END NETS\nSCANCHAINS 0 ;\nEND SCANCHAINS\nEND DESIGN\n";
  }
  const int threads = omp_get_max_threads();
  vector<string> errors;
  for (int n : {1, 4}) {
    omp_set_num_threads(n);
    try {
      readDef(path, lib);
    } catch (const std::runtime_error &e) {
      errors.push_back(e.what());
    }
  }
  omp_set_num_threads(threads);
  std::remove(path.c_str());
  // Line 1 header, 2 NETS, 3..4100 records (two span two lines), 4101 END NETS.
  const string expected = path + ":4102: unsupported DEF section SCANCHAINS";
  assert(errors.size() == 2 && errors[0] == expected && errors[1] == expected);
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
// OpenROAD's default grid (dbBlock::getGCellTileSize): 15 x the middle of
// the even-rounded preferred-direction track spacings of routing layers 2-4.
void defaultGrid(const Library &lib) {
  const vector<Track> asap7{{"X", "M1", 9, 100, 36}, {"Y", "M1", 9, 100, 36}, {"X", "M2", 9, 100, 36},
                            {"Y", "M2", 45, 31, 270}, {"Y", "M2", 81, 31, 270}, {"Y", "M2", 117, 31, 270},
                            {"Y", "M2", 153, 31, 270}, {"Y", "M2", 189, 31, 270}, {"Y", "M2", 225, 31, 270},
                            {"Y", "M2", 270, 31, 270}, {"X", "M3", 9, 234, 36}, {"Y", "M4", 12, 175, 48}};
  // M2 averages ceil(8325 / 217) = 39, rounded down to 38: tile 570 (as in ORFS's ASAP7 DEFs).
  assert(defaultGCellGrid(lib, asap7, {0, 0}, {8407, 8407}, 1000) ==
         "GCELLGRID X 0 DO 14 STEP 570 ;\nGCELLGRID Y 0 DO 14 STEP 570 ;\n");
  // Any die origin: the grid starts at the lower-left corner; one cell at least.
  assert(defaultGCellGrid(lib, asap7, {-1000, 200}, {2000, 500}, 1000) ==
         "GCELLGRID X -1000 DO 5 STEP 570 ;\nGCELLGRID Y 200 DO 1 STEP 570 ;\n");
  // Only M1-M3 have tracks: M3's spacing alone (36 x 15).
  vector<Track> three(asap7.begin(), asap7.end() - 1);
  assert(defaultGCellGrid(lib, three, {0, 0}, {1080, 1080}, 1000) ==
         "GCELLGRID X 0 DO 2 STEP 540 ;\nGCELLGRID Y 0 DO 2 STEP 540 ;\n");
  // No M1 tracks: OpenROAD has no grid either (GRT-701), so none is written.
  assert(defaultGCellGrid(lib, vector<Track>(asap7.begin() + 2, asap7.end()), {0, 0}, {8407, 8407}, 1000).empty());
  // Mixed units: 2000 OpenDB units/um, a 1000 units/um DEF. Spacings 78/72/96
  // DB units, tile 1170, written back as STEP 585 (rounding 39 first gave 570).
  Library db2000 = lib;
  db2000.databaseMicrons = 2000;
  const vector<Track> steps{{"X", "M1", 0, 84, 36}, {"Y", "M2", 0, 77, 39}, {"X", "M3", 0, 84, 36},
                            {"Y", "M4", 0, 63, 48}};
  assert(lib.databaseMicrons == 1000 && defaultGCellGrid(lib, steps, {0, 0}, {3000, 3000}, 1000) ==
                                            "GCELLGRID X 0 DO 5 STEP 570 ;\nGCELLGRID Y 0 DO 5 STEP 570 ;\n");
  assert(defaultGCellGrid(db2000, steps, {0, 0}, {3000, 3000}, 1000) ==
         "GCELLGRID X 0 DO 5 STEP 585 ;\nGCELLGRID Y 0 DO 5 STEP 585 ;\n");
  // A measured zero spacing is a value, not an error: two coincident one-track
  // M2 patterns average 0, and the middle of 0/36/48 is 36 (tile 540).
  const vector<Track> zero{{"X", "M1", 0, 84, 36}, {"Y", "M2", 45, 1, 39}, {"Y", "M2", 45, 1, 39},
                           {"X", "M3", 0, 84, 36}, {"Y", "M4", 0, 63, 48}};
  assert(defaultGCellGrid(lib, zero, {0, 0}, {3000, 3000}, 1000) ==
         "GCELLGRID X 0 DO 5 STEP 540 ;\nGCELLGRID Y 0 DO 5 STEP 540 ;\n");
  // M2 without a preferred-direction (Y) pattern is an OpenROAD error: no grid.
  const vector<Track> missing{{"X", "M1", 0, 84, 36}, {"X", "M2", 0, 84, 36}, {"X", "M3", 0, 84, 36},
                              {"Y", "M4", 0, 63, 48}};
  assert(defaultGCellGrid(lib, missing, {0, 0}, {3000, 3000}, 1000).empty());
}
int main(int argc, char **argv) {
  assert(argc == 2);
  orientations();
  const string cells = "tests/io/cells.lef", path = "tests/io/placed.def";
  Library lib;
  readLef(argv[1], lib);
  readLef(cells, lib);
  buildTechnology(lib, "");
  defaultGrid(lib);
  macroOrigin(lib);
  parallelRecords(lib);
  chunkedDiagnosticLine(lib);
  {
    // Lead cuts keep the diagonal cut spacing to each other: two V1 18 x 18
    // offset (36, 36) have a 25.5 nm diagonal gap, clear of the 18 nm
    // spacing but not of the 27 nm diagonal one; (39, 36) clear both.
    assert(rule::cutDiagonalSpacing[0] == 27 && rule::cutSpacing[0] == 18);
    brx::io::LayerShapes cuts(rule::cutSpacing[0], 0, {}, rule::cutDiagonalSpacing[0]);
    cuts.add({"V1", 991, 991, 1009, 1009}, 1);
    assert(!cuts.clear({"V1", 1027, 1027, 1045, 1045}, 2));
    assert(cuts.clear({"V1", 1030, 1027, 1048, 1045}, 2));
    assert(cuts.clear({"V1", 991, 1027, 1009, 1045}, 2)); // aligned: 18 nm
  }
  assert(lib.layers.at("M4").pitch == 48 && lib.layers.at("V4").type == "CUT");
  const auto &m = lib.masters.at("io_test");
  assert(m.width == 108 && m.height == 270 && m.obs.size() == 1);
  const auto &shapes = m.pin("P").shapes;
  assert(shapes.size() == 2 && has(shapes, "M1", 36, 18, 54, 171) && has(shapes, "M1", 36, 171, 72, 189));
  Design d = readDef(path, lib);
  assert(d.gcellPitch[0] == 570 && d.gcellPitch[1] == 600 && d.gcellOrigin[1] == 12 && d.nets.size() == 1 &&
         d.specialNets.count("VDD"));
  {
    // Without a GCELLGRID the worker windows follow the grid readDef writes
    // (ng45 eco/pnr brxfail cases: the old 570 fallback made 3990-unit
    // workers where check_drc uses 7 x 5700, and closure failed on them).
    // OpenROAD needs M1 tracks for its grid: add them, drop the GCELLGRID.
    std::ifstream in(path);
    string stripped;
    for (string line; getline(in, line);)
      if (line.rfind("GCELLGRID", 0) != 0)
        stripped += line + (line.rfind("DIEAREA", 0) ? "\n" : "\nTRACKS X 0 DO 111 STEP 36 LAYER M1 ;\n");
    const string bare = "build/test_readers_nogrid.def";
    std::ofstream(bare) << stripped;
    Design g = readDef(bare, lib);
    auto at = g.text.find("GCELLGRID X ");
    int x0, nx, sx, y0, ny, sy;
    assert(at != string::npos && std::sscanf(g.text.c_str() + at,
                                             "GCELLGRID X %d DO %d STEP %d ; GCELLGRID Y %d DO %d STEP %d", &x0,
                                             &nx, &sx, &y0, &ny, &sy) == 6);
    assert(sx > 0 && sy > 0 && g.gcellPitch[0] == sx && g.gcellPitch[1] == sy && g.gcellOrigin[0] == x0 &&
           g.gcellOrigin[1] == y0);
    std::remove(bare.c_str());
  }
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
