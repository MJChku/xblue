// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/io/reader.hpp"
#include <algorithm>
#include <optional>
namespace brx::io {
namespace {
struct WirePoint {
  Point p;
  int extension;
};
void wire(Reader &r, Design &d, const string &layer, int width, WirePoint a, WirePoint b) {
  int h = width / 2;
  if (a.p.x == b.p.x && a.p.y == b.p.y)
    return;
  bool horizontal = a.p.y == b.p.y;
  if (!horizontal && a.p.x != b.p.x)
    r.error("diagonal special wire on " + layer);
  if (horizontal ? a.p.x > b.p.x : a.p.y > b.p.y)
    std::swap(a, b);
  d.fixed.push_back({layer, a.p.x - (horizontal ? a.extension : h), a.p.y - (horizontal ? h : a.extension),
                     b.p.x + (horizontal ? b.extension : h), b.p.y + (horizontal ? h : b.extension)});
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
} // namespace
void readSpecial(Reader &r, Design &d, const Library &lib) {
  string name = r.take(), layer;
  int width = 0;
  std::optional<WirePoint> last;
  if (!d.specialNets.insert(name).second)
    r.error("duplicate SPECIALNET " + name);
  while (r.accept("(")) {
    r.take();
    r.take();
    r.expect(")");
  }
  auto start = [&]() {
    layer = r.take();
    auto it = lib.layers.find(layer);
    if (it == lib.layers.end() || it->second.type != "ROUTING")
      r.error("unknown special routing layer " + layer);
    width = r.integer();
    if (width < 0)
      r.error("negative special wire width");
    last.reset();
  };
  while (!r.accept(";")) {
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
      } else if (key == "RECT") {
        string l = r.take();
        if (r.accept("MASK"))
          r.integer();
        auto a = r.point(), b = r.point();
        d.fixed.push_back({l, a.x, a.y, b.x, b.y});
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
        wire(r, d, layer, width, *last, next);
      }
      last = next;
    } else if (last) {
      string via = r.take(), orient = "N";
      auto geometry = d.viaGeometry.find(via);
      if (geometry == d.viaGeometry.end()) {
        const vector<Shape> *shapes = nullptr;
        if (auto it = d.vias.find(via); it != d.vias.end())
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
}
} // namespace brx::io
