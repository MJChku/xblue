// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/io/reader.hpp"
#include <algorithm>
namespace brx::io {
void readObstruction(Reader &r, Design &d, bool fill) {
  if (!fill && r.accept("PLACEMENT")) {
    r.statement();
    return;
  }
  r.expect("LAYER");
  string layer = r.take();
  auto first = d.fixed.size();
  int clearance = 0;
  while (!r.accept(";")) {
    if (r.accept("RECT")) {
      auto a = r.point(), b = r.point();
      if (a.x >= b.x || a.y >= b.y)
        r.error("invalid obstruction rectangle on " + layer);
      d.fixed.push_back({layer, a.x, a.y, b.x, b.y});
    } else if (r.accept("POLYGON")) {
      vector<Point> pts;
      while (r.peek() == "(")
        pts.push_back(r.point());
      auto shapes = polygon(layer, pts);
      d.fixed.insert(d.fixed.end(), shapes.begin(), shapes.end());
    } else {
      r.expect("+");
      string key = r.take();
      if (key == "MASK")
        r.integer();
      else if (fill && key == "OPC")
        continue;
      else if (!fill && key == "COMPONENT")
        r.take();
      else if (!fill && (key == "EXCEPTPGNET" || key == "PUSHDOWN" || key == "SLOTS" || key == "FILLS"))
        continue;
      else if (!fill && (key == "SPACING" || key == "DESIGNRULEWIDTH")) {
        int distance = r.integer();
        if (distance < 0)
          r.error("negative blockage " + key);
        clearance = std::max(distance, clearance);
      } else
        r.error("unsupported obstruction modifier " + key);
    }
  }
  if (first == d.fixed.size())
    r.error("missing obstruction geometry on " + layer);
  for (size_t i = first; i < d.fixed.size(); ++i) {
    auto &s = d.fixed[i];
    s.x1 -= clearance;
    s.y1 -= clearance;
    s.x2 += clearance;
    s.y2 += clearance;
  }
}
} // namespace brx::io
