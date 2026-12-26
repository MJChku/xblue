// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/io/reader.hpp"
#include <limits>
#include <algorithm>
#include <cmath>
#include <omp.h>

namespace brx::io {
namespace {
Component readCell(Reader &r) {
  Component c;
  c.name = r.take();
  c.master = r.take();
  while (!r.accept(";")) {
    r.expect("+");
    string key = r.take();
    if (key == "PLACED" || key == "FIXED" || key == "COVER") {
      c.at = r.point();
      c.orient = r.take();
      place({"", 0, 0, 1, 1}, c.orient, c.at);
    } else if (key == "SOURCE" || key == "WEIGHT" || key == "REGION" || key == "EEQMASTER") {
      r.take();
    } else if (key == "PROPERTY" || key == "HALO" || key == "ROUTEHALO") {
      if (key == "ROUTEHALO")
        r.error("unsupported routing halo on " + c.name);
      while (r.peek() != "+" && r.peek() != ";")
        r.take();
    } else
      r.error("unsupported component " + c.name + " attribute " + key);
  }
  if (c.orient.empty())
    r.error("unplaced component " + c.name);
  return c;
}
Signal readNet(Reader &r) {
  Signal n;
  n.name = r.take();
  while (r.accept("(")) {
    auto a = r.take(), b = r.take();
    r.expect(")");
    n.terms.emplace_back(std::move(a), std::move(b));
  }
  while (r.peek() != ";") {
    r.expect("+");
    string key = r.take();
    if (key == "NONDEFAULTRULE")
      n.ndr = r.take();
    else if (key == "ROUTED" || key == "FIXED" || key == "COVER" || key == "SHIELD" || key == "NOSHIELD" ||
             key == "RECT" || key == "VIRTUAL")
      r.error("signal net " + n.name + " has existing " + key +
              " geometry; incremental routing is unsupported");
    else if (key == "USE" || key == "SOURCE" || key == "WEIGHT" || key == "ESTCAP" || key == "FREQUENCY" ||
             key == "XTALK" || key == "PATTERN" || key == "ORIGINAL")
      r.take();
    else if (key == "PROPERTY") {
      while (r.peek() != "+" && r.peek() != ";")
        r.take();
    } else
      r.error("unsupported net " + n.name + " attribute " + key);
  }
  n.semicolon = r.position();
  r.expect(";");
  return n;
}
// Most placed DEFs have many independent component and signal records.
// Raw semicolons provide candidate block boundaries. The grammar checks
// the record count and ending token of every block before publishing it.
template <class T, class Parse> bool readRecords(Reader &r, int count, vector<T> &out, Parse parse) {
  constexpr int chunk = 2048;
  if (count < 2 * chunk || omp_get_max_threads() == 1)
    return false;
  const auto &text = r.source();
  size_t pos = r.position();
  vector<size_t> starts{pos};
  for (int i = 1; i <= count; ++i) {
    pos = text.find(';', pos);
    if (pos == string::npos)
      return false;
    ++pos;
    if (i % chunk == 0 || i == count)
      starts.push_back(pos);
  }
  vector<T> records(count);
  vector<char> valid(starts.size() - 1);
#pragma omp parallel for schedule(dynamic, 1)
  for (size_t b = 0; b < valid.size(); ++b)
    try {
      Reader part(text, r.file(), starts[b]);
      for (size_t i = b * chunk; i < std::min<size_t>(count, (b + 1) * chunk); ++i) {
        part.expect("-");
        records[i] = parse(part);
      }
      Reader next(text, r.file(), starts[b + 1]);
      valid[b] = part.position() == next.position();
    } catch (const std::runtime_error &) {
      // Escaped or quoted semicolon, or invalid input. Retry with line numbers.
    }
  if (!std::all_of(valid.begin(), valid.end(), [](char v) { return v; }))
    return false;
  out = std::move(records);
  r.resumeAt(pos);
  return true;
}
void grid(Reader &r, Design &d, bool global) {
  string axis = r.take();
  if (axis != "X" && axis != "Y")
    r.error("invalid grid axis " + axis);
  int start = r.integer();
  r.expect("DO");
  int count = r.integer();
  r.expect("STEP");
  int step = r.integer();
  if (start < 0 || count <= 0 || step <= 0 || start + 1LL * (count - 1) * step > 100000000)
    r.error("invalid grid range");
  if (global) {
    int i = axis == "Y";
    if (d.gcellPitch[i])
      r.error("multiple GCELLGRID patterns on " + axis + " require an external guide");
    d.gcellPitch[i] = step;
    d.gcellOrigin[i] = start;
  } else {
    if (r.accept("MASK")) {
      r.integer();
      r.accept("SAMEMASK");
    }
    r.expect("LAYER");
    do {
      d.tracks.push_back({axis, r.take(), start, count, step});
    } while (r.peek() != ";");
  }
  r.expect(";");
}
} // namespace
// OpenROAD's grid for a block without GCELLGRID (OpenROAD 4589d89a40, the
// openroad/orfs image): GlobalRouter::initGrid (grt/src/GlobalRouter.cpp:4016)
// takes a square tile of dbBlock::getGCellTileSize (odb/src/db/dbBlock.cpp:2513):
// 15 times the middle of the even-rounded average track spacings of routing
// layers 2, 3 and 4 (or of the top routed layer below 4), where the top
// routed layer is the last of the leading routing layers with tracks
// (GlobalRouter::computeMaxRoutingLayer, :5071) and a layer's spacing is its
// one preferred-direction pattern step, or ceil(span / tracks) over several
// (dbTrackGrid::getAverageTrackSpacing, odb/src/db/dbTrackGrid.cpp:270, 352).
// FastRouteCore::updateDbCongestion (grt/src/fastroute/src/FastRoute.cpp:1300)
// stores max(1, die / tile) cells from the die's lower-left corner, and
// defout writes them as below (odb/src/defout/defout_impl.cpp:346).
// All of it is in OpenDB units: the LEF DATABASE MICRONS (1000 without one,
// lefin.cpp:93), DEF values scaled by the integer dbu / DEF units
// (definBase::units, defin/definBase.cpp:25); defout converts back by
// truncating value * DEF units / dbu (defout_impl.h:60).
string defaultGCellGrid(const Library &lib, const vector<Track> &tracks, Point low, Point high, int defUnits) {
  const int dbu = lib.databaseMicrons ? lib.databaseMicrons : 1000;
  const long long scale = defUnits > 0 ? dbu / defUnits : 0;
  if (scale <= 0)
    return "";
  vector<const Layer *> routing;
  vector<string> names;
  for (const auto &name : lib.layerOrder)
    if (lib.layers.at(name).type == "ROUTING") {
      routing.push_back(&lib.layers.at(name));
      names.push_back(name);
    }
  size_t top = 0;
  while (top < names.size() && std::any_of(tracks.begin(), tracks.end(),
                                           [&](const Track &t) { return t.layer == names[top]; }))
    ++top;
  // 1-based routing level; -1 where OpenROAD reports an error (no direction
  // or no preferred-direction pattern). A measured spacing may be 0.
  auto spacing = [&](size_t level) -> long long {
    const Layer &l = *routing[level - 1];
    if (l.direction != "HORIZONTAL" && l.direction != "VERTICAL")
      return -1;
    const string axis = l.direction == "HORIZONTAL" ? "Y" : "X";
    vector<const Track *> patterns;
    for (const auto &t : tracks)
      if (t.layer == names[level - 1] && t.axis == axis)
        patterns.push_back(&t);
    if (patterns.empty())
      return -1;
    long long step;
    if (patterns.size() == 1)
      step = patterns[0]->step * scale;
    else {
      vector<long long> at;
      for (auto *t : patterns)
        for (int i = 0; i < t->count; ++i)
          at.push_back((t->start + 1LL * i * t->step) * scale);
      std::sort(at.begin(), at.end());
      at.erase(std::unique(at.begin(), at.end()), at.end());
      step = (long long)std::ceil(float(at.back() - at.front()) / at.size());
    }
    return step % 2 == 0 ? step : step - 1;
  };
  long long tile = 0;
  if (top >= 4) {
    std::array<long long, 3> s{spacing(2), spacing(3), spacing(4)};
    if (*std::min_element(s.begin(), s.end()) >= 0) {
      std::sort(s.begin(), s.end());
      tile = s[1] * 15;
    }
  } else if (top >= 1)
    tile = spacing(top) * 15;
  if (tile <= 0)
    return "";
  auto def = [&](long long v) { return std::to_string(int(double(v) * (double(defUnits) / double(dbu)))); };
  auto count = [&](int lo, int hi) { return std::to_string(std::max(1LL, (hi - lo) * scale / tile)); };
  return "GCELLGRID X " + def(low.x * scale) + " DO " + count(low.x, high.x) + " STEP " + def(tile) +
         " ;\nGCELLGRID Y " + def(low.y * scale) + " DO " + count(low.y, high.y) + " STEP " + def(tile) + " ;\n";
}
Design readDef(const string &path, const Library &lib) {
  Design d;
  d.text = readText(path);
  Reader r(d.text, path);
  std::set<string> sections;
  bool finished = false, named = false;
  Point low, high;
  size_t tracksEnd = string::npos;
  while (!r.eof()) {
    size_t sectionStart = r.position();
    string key = r.take();
    if (key == "END") {
      r.expect("DESIGN");
      if (!r.eof())
        r.error("data after END DESIGN");
      finished = true;
      break;
    }
    if (key == "DESIGN") {
      if (named)
        r.error("duplicate DESIGN");
      named = true;
      r.take();
      r.expect(";");
      continue;
    }
    if (key == "VERSION" || key == "DIVIDERCHAR" || key == "BUSBITCHARS" || key == "ROW" ||
        key == "HISTORY" || key == "NAMESCASESENSITIVE" || key == "TECHNOLOGY") {
      r.statement();
      continue;
    }
    if (key == "UNITS") {
      if (d.units)
        r.error("duplicate UNITS");
      r.expect("DISTANCE");
      r.expect("MICRONS");
      d.units = r.integer();
      r.expect(";");
      continue;
    }
    if (key == "DIEAREA") {
      if (d.width)
        r.error("duplicate DIEAREA");
      auto a = r.point(), b = r.point();
      if (a.x || a.y || b.x <= 0 || b.y <= 0)
        r.error("expected rectangular DIEAREA with lower-left (0 0)");
      d.width = b.x;
      d.height = b.y;
      low = a;
      high = b;
      r.expect(";");
      continue;
    }
    if (key == "TRACKS" || key == "GCELLGRID") {
      grid(r, d, key == "GCELLGRID");
      if (key == "TRACKS")
        tracksEnd = r.position();
      continue;
    }
    if (key == "PROPERTYDEFINITIONS") {
      r.end(key);
      continue;
    }
    if (!sections.insert(key).second)
      r.error("duplicate DEF section " + key);
    if (key != "COMPONENTS" && key != "PINS" && key != "NETS" && key != "SPECIALNETS" && key != "BLOCKAGES" &&
        key != "VIAS" && key != "NONDEFAULTRULES" && key != "GROUPS" && key != "REGIONS" && key != "FILLS")
      r.error("unsupported DEF section " + key);
    if (d.viaInsert == string::npos)
      d.viaInsert = sectionStart;
    if (key == "VIAS") {
      d.viaCountOffset = r.position();
      d.viaCountLength = r.peek().size();
    }
    int count = r.integer();
    r.expect(";");
    if (count < 0)
      r.error("negative " + key + " count");
    if (key == "NETS")
      d.firstNet = r.position();
    bool parsed = (key == "COMPONENTS" && readRecords(r, count, d.cells, readCell)) ||
                  (key == "NETS" && readRecords(r, count, d.nets, readNet));
    for (int i = 0; !parsed && i < count; ++i) {
      r.expect("-");
      if (key == "COMPONENTS")
        d.cells.push_back(readCell(r));
      else if (key == "PINS")
        readPort(r, d);
      else if (key == "NETS")
        d.nets.push_back(readNet(r));
      else if (key == "SPECIALNETS")
        readSpecial(r, d, lib);
      else if (key == "VIAS")
        readDefVia(r, d, lib);
      else if (key == "NONDEFAULTRULES")
        readNdr(r, d, lib);
      else if (key == "BLOCKAGES" || key == "FILLS")
        readObstruction(r, d, key == "FILLS");
      else
        r.statement(); // placement groups and regions, preserved in the DEF
    }
    if (key == "VIAS")
      d.viaEntries = r.position();
    r.expect("END");
    r.expect(key);
  }
  if (!finished || !named || !d.width || !d.height || d.units != dbuPerMicron || !sections.count("NETS"))
    r.error("incomplete DEF or UNITS differing from the pre-scanned " + std::to_string(dbuPerMicron) + " DBU/um");
  // OpenROAD's detailed router needs a GCELLGRID: without one, write the grid
  // OpenROAD would build, in DEF order right after the last TRACKS statement.
  if (!d.gcellPitch[0] && !d.gcellPitch[1] && tracksEnd != string::npos) {
    string grid = defaultGCellGrid(lib, d.tracks, low, high, d.units);
    // The checker's worker windows follow the grid it reads: the one written
    // here, exactly as if the input had carried it.
    int x0, nx, sx, y0, ny, sy;
    if (std::sscanf(grid.c_str(), "GCELLGRID X %d DO %d STEP %d ; GCELLGRID Y %d DO %d STEP %d", &x0, &nx, &sx,
                    &y0, &ny, &sy) == 6) {
      d.gcellPitch = {sx, sy};
      d.gcellOrigin = {x0, y0};
    }
    d.text.insert(tracksEnd, grid);
    for (size_t *offset : {&d.viaInsert, &d.viaCountOffset, &d.viaEntries, &d.firstNet})
      if (*offset != string::npos && *offset >= tracksEnd)
        *offset += grid.size();
    for (auto &n : d.nets)
      if (n.semicolon >= tracksEnd)
        n.semicolon += grid.size();
  }
  return d;
}
} // namespace brx::io
