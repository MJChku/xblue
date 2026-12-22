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
    if (!lib.layers.count(layer) || lib.layers.at(layer).type != "ROUTING")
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
      const vector<Shape> *shapes = nullptr;
      if (auto it = d.vias.find(via); it != d.vias.end())
        shapes = &it->second;
      else if (auto it = lib.vias.find(via); it != lib.vias.end())
        shapes = &it->second;
      if (!shapes)
        r.error("unknown fixed via " + via + " on special net " + name);
      static const std::set<string> orientations{"N", "S", "E", "W", "FN", "FS", "FE", "FW"};
      if (orientations.count(r.peek()))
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
      std::set<string> metals;
      for (auto s : *shapes) {
        auto it = lib.layers.find(s.layer);
        if (it == lib.layers.end())
          r.error("unknown fixed via layer " + s.layer);
        if (it->second.type == "ROUTING")
          metals.insert(s.layer);
        for (int j = 0; j < ny; ++j)
          for (int i = 0; i < nx; ++i)
            d.fixed.push_back(place(s, orient, {last->p.x + i * dx, last->p.y + j * dy}));
      }
      if (metals.size() != 2 || !metals.erase(layer))
        r.error("fixed via " + via + " does not connect layer " + layer);
      layer = *metals.begin();
    } else
      r.error("unsupported special-net geometry on " + name);
  }
}
} // namespace brx::io
