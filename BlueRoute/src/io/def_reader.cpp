// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/io/reader.hpp"
#include <limits>
#include <algorithm>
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
Design readDef(const string &path, const Library &lib) {
  Design d;
  d.text = readText(path);
  Reader r(d.text, path);
  std::set<string> sections;
  bool finished = false, named = false;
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
      r.expect(";");
      continue;
    }
    if (key == "TRACKS" || key == "GCELLGRID") {
      grid(r, d, key == "GCELLGRID");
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
  if (!finished || !named || !d.width || !d.height || d.units != 1000 || !sections.count("NETS"))
    r.error("incomplete DEF or units other than 1000 DBU/um");
  return d;
}
} // namespace brx::io
