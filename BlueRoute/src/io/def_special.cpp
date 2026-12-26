// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/io/reader.hpp"
#include <algorithm>
#include <optional>
#include <omp.h>
namespace brx::io {
namespace {
struct WirePoint {
  Point p;
  int extension;
};
// OpenROAD reads a special-net box without SHAPE as a path whose ends
// extend by half its width (drt io getSBoxCoords and setNets). A RECT takes
// the direction of its even sides, the narrower one when both are even.
Shape shapeless(Shape s) {
  int dx = s.x2 - s.x1, dy = s.y2 - s.y1;
  bool xEven = dx % 2 == 0, yEven = dy % 2 == 0;
  if (yEven && (!xEven || dy < dx)) {
    s.x1 -= dy / 2;
    s.x2 += dy / 2;
  } else if (xEven) {
    s.y1 -= dx / 2;
    s.y2 += dx / 2;
  }
  return s;
}
void wire(Reader &r, Design &d, const string &layer, int width, WirePoint a, WirePoint b, bool shaped) {
  int h = width / 2;
  if (a.p.x == b.p.x && a.p.y == b.p.y)
    return;
  bool horizontal = a.p.y == b.p.y;
  if (!horizontal && a.p.x != b.p.x)
    r.error("diagonal special wire on " + layer);
  if (horizontal ? a.p.x > b.p.x : a.p.y > b.p.y)
    std::swap(a, b);
  int ea = a.extension + (shaped ? 0 : h), eb = b.extension + (shaped ? 0 : h);
  d.fixed.push_back({layer, a.p.x - (horizontal ? ea : h), a.p.y - (horizontal ? h : ea),
                     b.p.x + (horizontal ? eb : h), b.p.y + (horizontal ? h : eb)});
}
// Group consecutive equal cut rectangles at a constant pitch.
vector<CutRun> cutRuns(const vector<Shape> &shapes, const Library &lib) {
  vector<CutRun> runs;
  Shape previous;
  for (const auto &s : shapes) {
    if (lib.layers.at(s.layer).type == "ROUTING")
      continue;
    if (!runs.empty()) {
      auto &run = runs.back();
      const auto &f = run.first;
      Point step{s.x1 - previous.x1, s.y1 - previous.y1};
      if (s.layer == f.layer && s.clearance == f.clearance && s.x2 - s.x1 == f.x2 - f.x1 &&
          s.y2 - s.y1 == f.y2 - f.y1 && (step.x || step.y) &&
          (run.count == 1 || (step.x == run.step.x && step.y == run.step.y))) {
        run.step = step;
        ++run.count;
        previous = s;
        continue;
      }
    }
    runs.push_back({s, 1, {0, 0}});
    previous = s;
  }
  return runs;
}
bool readPaths(Reader &r, Design &d, const Design &definitions, const Library &lib, const string &name,
               size_t stop, bool batch);
bool readPathChunks(Reader &r, Design &d, const Library &lib, const string &name) {
  const auto &text = r.source();
  size_t first = r.position();
  // Candidate boundaries are cheap to find in a multiline power grid.
  // Each parser must reach precisely the next boundary at the top of
  // the path grammar. Quotes, escapes or continuations that cross one
  // invalidate the trial; the original reader then parses normally.
  size_t end = text.find(';', first);
  if (end == string::npos)
    return false;
  constexpr size_t grain = 256 * 1024;
  vector<size_t> starts{first};
  while (end - starts.back() > grain) {
    size_t pos = starts.back() + grain;
    do {
      pos = text.find('\n', pos);
      if (pos == string::npos || ++pos >= end)
        break;
      while (pos < end && (text[pos] == ' ' || text[pos] == '\t'))
        ++pos;
      if (text.compare(pos, 3, "NEW") == 0 && pos + 3 < end &&
          (text[pos + 3] == ' ' || text[pos + 3] == '\t')) {
        starts.push_back(pos);
        break;
      }
    } while (pos < end);
    if (pos >= end)
      break;
  }
  if (starts.size() < 3)
    return false;
  vector<Design> parts(starts.size() - 1);
  vector<char> valid(parts.size());
#pragma omp parallel for schedule(dynamic, 1)
  for (size_t i = 0; i < parts.size(); ++i)
    try {
      Reader part(text, r.file(), starts[i]);
      valid[i] = readPaths(part, parts[i], d, lib, name, starts[i + 1], false);
    } catch (const std::runtime_error &) {
      // Retry serially to report the original location.
    }
  if (!std::all_of(valid.begin(), valid.end(), [](char v) { return v; }))
    return false;
  size_t metal = d.fixed.size(), cuts = d.fixedCuts.size();
  for (auto &part : parts) {
    metal += part.fixed.size();
    cuts += part.fixedCuts.size();
  }
  d.fixed.reserve(metal);
  d.fixedCuts.reserve(cuts);
  for (auto &part : parts) {
    d.fixed.insert(d.fixed.end(), std::make_move_iterator(part.fixed.begin()),
                   std::make_move_iterator(part.fixed.end()));
    d.fixedCuts.insert(d.fixedCuts.end(), std::make_move_iterator(part.fixedCuts.begin()),
                       std::make_move_iterator(part.fixedCuts.end()));
    d.viaGeometry.merge(part.viaGeometry);
  }
  r.resumeAt(starts.back());
  return true;
}
bool readPaths(Reader &r, Design &d, const Design &definitions, const Library &lib, const string &name,
               size_t stop, bool batch) {
  string layer;
  int width = 0;
  bool shaped = false;
  std::optional<WirePoint> last;
  auto start = [&]() {
    shaped = false;
    layer = r.take();
    auto it = lib.layers.find(layer);
    if (it == lib.layers.end() || it->second.type != "ROUTING")
      r.error("unknown special routing layer " + layer);
    width = r.integer();
    if (width < 0)
      r.error("negative special wire width");
    last.reset();
  };
  while (r.position() < stop && !r.accept(";")) {
    if (batch && r.peek() == "NEW") {
      batch = false;
      readPathChunks(r, d, lib, name);
    }
    if (r.accept("+")) {
      string key = r.take();
      if (key == "ROUTED" || key == "FIXED" || key == "COVER")
        start();
      else if (key == "SHIELD") {
        r.take();
        start();
      } else if (key == "FIXEDBUMP")
        continue;
      else if (key == "PROPERTY") {
        while (r.peek() != "+" && r.peek() != ";")
          r.take();
      } else if (key == "SHAPE" || key == "MASK") {
        r.take();
        shaped |= key == "SHAPE";
      } else if (key == "RECT") {
        string l = r.take();
        if (r.accept("MASK"))
          r.integer();
        auto a = r.point(), b = r.point();
        Shape box{l, a.x, a.y, b.x, b.y};
        d.fixed.push_back(shaped ? box : shapeless(box));
        layer.clear();
        last.reset();
      } else if (key == "POLYGON") {
        string l = r.take();
        if (r.accept("MASK"))
          r.integer();
        vector<Point> pts;
        while (r.peek() == "(")
          pts.push_back(r.point());
        auto ss = polygon(l, pts);
        d.fixed.insert(d.fixed.end(), ss.begin(), ss.end());
        layer.clear();
        last.reset();
      } else if (key == "USE" || key == "SOURCE" || key == "WEIGHT" || key == "ORIGINAL" ||
                 key == "VOLTAGE" || key == "PATTERN") {
        r.take();
        layer.clear();
        last.reset();
      } else
        r.error("unsupported SPECIALNET " + name + " attribute " + key);
    } else if (r.accept("NEW"))
      start();
    else if (!layer.empty() && r.accept("MASK"))
      r.integer();
    else if (!layer.empty() && r.accept("(")) {
      auto coordinate = [&](bool x) {
        if (!r.accept("*"))
          return r.integer();
        if (!last)
          r.error("wildcard in first route point");
        return x ? last->p.x : last->p.y;
      };
      WirePoint next{{coordinate(true), coordinate(false)}, 0};
      if (r.peek() != ")")
        next.extension = r.integer();
      if (next.extension < 0)
        r.error("negative wire extension");
      r.expect(")");
      if (last) {
        if (!width)
          r.error("zero-width special wire");
        wire(r, d, layer, width, *last, next, shaped);
      }
      last = next;
    } else if (last) {
      string via = r.take(), orient = "N";
      auto geometry = d.viaGeometry.find(via);
      if (geometry == d.viaGeometry.end()) {
        const vector<Shape> *shapes = nullptr;
        if (auto it = definitions.vias.find(via); it != definitions.vias.end())
          shapes = &it->second;
        else if (auto it = lib.vias.find(via); it != lib.vias.end())
          shapes = &it->second;
        if (!shapes)
          r.error("unknown fixed via " + via + " on special net " + name);
        ViaGeometry g;
        for (const auto &s : *shapes) {
          auto it = lib.layers.find(s.layer);
          if (it == lib.layers.end())
            r.error("unknown fixed via layer " + s.layer);
          if (it->second.type == "ROUTING") {
            g.metals.insert(s.layer);
            g.metal.push_back(s);
          }
        }
        g.cuts = cutRuns(*shapes, lib);
        geometry = d.viaGeometry.emplace(via, std::move(g)).first;
      }
      const auto &g = geometry->second;
      auto o = r.peek();
      if (o == "N" || o == "S" || o == "E" || o == "W" || o == "FN" || o == "FS" || o == "FE" || o == "FW")
        orient = r.take();
      int nx = 1, ny = 1, dx = 0, dy = 0;
      if (r.accept("DO")) {
        nx = r.integer();
        r.expect("BY");
        ny = r.integer();
        r.expect("STEP");
        dx = r.integer();
        dy = r.integer();
      }
      if (nx < 1 || ny < 1 || 1LL * nx * ny > 1000000 || 1LL * nx * std::abs(dx) > 100000000 ||
          1LL * ny * std::abs(dy) > 100000000)
        r.error("invalid special via array");
      for (const auto &s : g.metal)
        for (int j = 0; j < ny; ++j)
          for (int i = 0; i < nx; ++i)
            d.fixed.push_back(place(s, orient, {last->p.x + i * dx, last->p.y + j * dy}));
      // Keep the cuts as runs. A placed run stays a run: orientation maps
      // the step as a vector.
      for (int j = 0; j < ny; ++j)
        for (int i = 0; i < nx; ++i)
          for (const auto &run : g.cuts) {
            auto step = place({"", run.step.x, run.step.y, run.step.x, run.step.y}, orient, {0, 0});
            d.fixedCuts.push_back({place(run.first, orient, {last->p.x + i * dx, last->p.y + j * dy}), run.count,
                                   {step.x1, step.y1}});
          }
      if (g.metals.size() != 2 || !g.metals.count(layer))
        r.error("fixed via " + via + " does not connect layer " + layer);
      layer = *g.metals.begin() == layer ? *g.metals.rbegin() : *g.metals.begin();
    } else
      r.error("unsupported special-net geometry on " + name);
  }
  return r.position() == stop;
}
} // namespace
void readSpecial(Reader &r, Design &d, const Library &lib) {
  string name = r.take();
  if (!d.specialNets.insert(name).second)
    r.error("duplicate SPECIALNET " + name);
  while (r.accept("(")) {
    r.take();
    r.take();
    r.expect(")");
  }
  readPaths(r, d, d, lib, name, string::npos, omp_get_max_threads() > 1);
}
} // namespace brx::io
