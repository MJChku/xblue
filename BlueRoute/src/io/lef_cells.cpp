// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/io/reader.hpp"
#include <algorithm>
namespace brx::io {
namespace {
void geometry(Reader &r, vector<Shape> &out) {
  string layer;
  while (!r.accept("END")) {
    string key = r.take();
    if (key == "LAYER") {
      layer = r.take();
      r.expect(";");
    } else if (key == "CLASS") {
      r.statement();
    } else if ((key == "RECT" || key == "POLYGON") && !layer.empty()) {
      if (key == "RECT") {
        Shape s{layer, r.nm(), r.nm(), r.nm(), r.nm()};
        if (s.x1 >= s.x2 || s.y1 >= s.y2)
          r.error("invalid rectangle on " + layer);
        out.push_back(s);
      } else {
        vector<Point> pts;
        while (r.peek() != ";")
          pts.push_back({r.nm(), r.nm()});
        auto rects = polygon(layer, pts);
        out.insert(out.end(), rects.begin(), rects.end());
      }
      r.expect(";");
    } else
      r.error("unsupported LEF geometry " + key + " on " + layer);
  }
}
Pin readPin(Reader &r) {
  Pin p;
  p.name = r.take();
  p.use = "SIGNAL";
  while (!r.accept("END")) {
    string key = r.take();
    if (key == "PORT")
      geometry(r, p.shapes);
    else if (key == "DIRECTION") {
      p.direction = r.take();
      r.statement();
    } else if (key == "USE") {
      p.use = r.take();
      r.expect(";");
    } else if (key == "SHAPE" || key == "PROPERTY" || key == "NETEXPR" || key.rfind("ANTENNA", 0) == 0)
      r.statement();
    else
      r.error("unsupported LEF PIN attribute " + key);
  }
  r.expect(p.name);
  return p;
}
} // namespace
void readMacro(Reader &r, Library &lib) {
  string name = r.take();
  Master m;
  Point origin;
  std::set<string> names;
  while (!r.accept("END")) {
    string key = r.take();
    if (key == "PIN") {
      auto p = readPin(r);
      if (!names.insert(p.name).second)
        r.error("duplicate pin " + p.name);
      m.pins.push_back(std::move(p));
    } else if (key == "OBS")
      geometry(r, m.obs);
    else if (key == "SIZE") {
      m.width = r.nm();
      r.expect("BY");
      m.height = r.nm();
      r.expect(";");
    } else if (key == "ORIGIN") {
      origin = {r.nm(), r.nm()};
      r.expect(";");
    } else if (key == "CLASS") {
      m.block = r.take() == "BLOCK";
      r.statement();
    } else if (key == "SYMMETRY" || key == "FOREIGN" || key == "SITE" || key == "PROPERTY")
      r.statement();
    else
      r.error("unsupported MACRO attribute " + key);
  }
  r.expect(name);
  // DEF places the transformed lower-left corner of SIZE. Normalize LEF
  // coordinates to that box before applying any instance orientation.
  if (origin.x || origin.y) {
    auto translate = [&](vector<Shape> &shapes) {
      for (auto &s : shapes) {
        s.x1 += origin.x;
        s.x2 += origin.x;
        s.y1 += origin.y;
        s.y2 += origin.y;
      }
    };
    for (auto &p : m.pins)
      translate(p.shapes);
    translate(m.obs);
  }
  if (m.width <= 0 || m.height <= 0 || !lib.masters.emplace(name, std::move(m)).second)
    r.error("invalid or duplicate master " + name);
}
} // namespace brx::io
