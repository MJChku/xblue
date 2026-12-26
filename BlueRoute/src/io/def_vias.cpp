// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/io/reader.hpp"
#include <algorithm>
namespace brx::io {
void readDefVia(Reader &r, Design &d, const Library &lib) {
  string name = r.take(), bottom, cut, top;
  vector<Shape> shapes;
  bool generated = false;
  Point size, spacing, origin, lower, upper, bo, to;
  int rows = 1, cols = 1;
  auto pair = [&]() { return Point{r.integer(), r.integer()}; };
  while (!r.accept(";")) {
    r.expect("+");
    string key = r.take();
    if (key == "RECT") {
      string layer = r.take();
      if (r.accept("MASK"))
        r.integer();
      if (!lib.layers.count(layer))
        r.error("unknown layer " + layer + " on " + name);
      auto a = r.point(), b = r.point();
      if (a.x >= b.x || a.y >= b.y)
        r.error("invalid via rectangle on " + name);
      shapes.push_back({layer, a.x, a.y, b.x, b.y});
    } else if (key == "VIARULE") {
      string rule = r.take();
      if (!lib.viaRules.count(rule))
        r.error("unknown VIARULE " + rule + " on " + name);
      generated = true;
    } else if (key == "CUTSIZE")
      size = pair();
    else if (key == "LAYERS") {
      bottom = r.take();
      cut = r.take();
      top = r.take();
    } else if (key == "CUTSPACING")
      spacing = pair();
    else if (key == "ENCLOSURE") {
      lower = pair();
      upper = pair();
    } else if (key == "ROWCOL") {
      rows = r.integer();
      cols = r.integer();
    } else if (key == "ORIGIN")
      origin = pair();
    else if (key == "OFFSET") {
      bo = pair();
      to = pair();
    } else
      r.error("unsupported DEF VIA " + name + " field " + key);
  }
  if (generated) {
    auto type = [&](const string &layer, const string &expected) {
      auto it = lib.layers.find(layer);
      return it != lib.layers.end() && it->second.type == expected;
    };
    if (!type(bottom, "ROUTING") || !type(cut, "CUT") || !type(top, "ROUTING") || bottom == top)
      r.error("invalid generated via layers on " + name);
    if (!shapes.empty() || top.empty() || size.x <= 0 || size.y <= 0 || (spacing.x < 0 && cols > 1) || (spacing.y < 0 && rows > 1) ||
        rows < 1 || cols < 1 || 1LL * rows * cols > 1000000 ||
        std::min({lower.x, lower.y, upper.x, upper.y}) < 0)
      r.error("invalid generated via " + name);
    long long dx = 1LL * cols * size.x + 1LL * (cols - 1) * spacing.x,
              dy = 1LL * rows * size.y + 1LL * (rows - 1) * spacing.y;
    if (dx > 10000000 || dy > 10000000)
      r.error("via array exceeds coordinate range");
    int x = origin.x - int(dx) / 2, y = origin.y - int(dy) / 2;
    for (int j = 0; j < rows; ++j)
      for (int i = 0; i < cols; ++i) {
        int a = x + i * (size.x + spacing.x), b = y + j * (size.y + spacing.y);
        shapes.push_back({cut, a, b, a + size.x, b + size.y});
      }
    auto metal = [&](string l, Point enc, Point offset) {
      shapes.push_back({l, x + offset.x - enc.x, y + offset.y - enc.y, x + int(dx) + offset.x + enc.x,
                        y + int(dy) + offset.y + enc.y});
    };
    metal(bottom, lower, bo);
    metal(top, upper, to);
  }
  if (shapes.empty() || lib.vias.count(name) || !d.vias.emplace(name, std::move(shapes)).second)
    r.error("empty or duplicate DEF via " + name);
}
} // namespace brx::io
