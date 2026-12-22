// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/io/reader.hpp"
namespace brx::io {
void readPort(Reader &r, Design &d) {
  Port pin;
  pin.name = r.take();
  vector<Shape> group;
  Point at;
  string orient = "N";
  auto finish = [&]() {
    for (auto s : group)
      pin.shapes.push_back(place(s, orient, at));
    group.clear();
    at = {};
    orient = "N";
  };
  while (!r.accept(";")) {
    r.expect("+");
    string key = r.take();
    if (key == "NET")
      pin.net = r.take();
    else if (key == "DIRECTION")
      pin.direction = r.take();
    else if (key == "USE" || key == "NETEXPR" || key == "SUPPLYSENSITIVITY" || key == "GROUNDSENSITIVITY")
      r.take();
    else if (key == "SPECIAL")
      continue;
    else if (key == "PORT")
      finish();
    else if (key == "PLACED" || key == "FIXED" || key == "COVER") {
      at = r.point();
      orient = r.take();
    } else if (key == "LAYER" || key == "POLYGON") {
      string layer = r.take();
      if (r.accept("MASK"))
        r.integer();
      int clearance = 0;
      if (r.peek() == "SPACING" || r.peek() == "DESIGNRULEWIDTH") {
        r.take();
        clearance = r.integer();
        if (clearance < 0)
          r.error("negative IO clearance on " + pin.name);
      }
      auto begin = group.size();
      if (key == "LAYER") {
        auto a = r.point(), b = r.point();
        if (a.x >= b.x || a.y >= b.y)
          r.error("invalid rectangle on IO " + pin.name);
        group.push_back({layer, a.x, a.y, b.x, b.y});
      } else {
        vector<Point> pts;
        while (r.peek() == "(")
          pts.push_back(r.point());
        auto shapes = polygon(layer, pts);
        group.insert(group.end(), shapes.begin(), shapes.end());
      }
      for (size_t i = begin; i < group.size(); ++i)
        group[i].clearance = clearance;
    } else
      r.error("unsupported IO pin " + pin.name + " attribute " + key);
  }
  finish();
  if (pin.net.empty())
    r.error("missing NET on IO pin " + pin.name);
  d.ports.push_back(std::move(pin));
}
} // namespace brx::io
