// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/io/design.hpp"
#include <algorithm>
#include <stdexcept>
namespace brx::io {
const Pin &Master::pin(const string &name) const {
  for (const auto &p : pins)
    if (p.name == name)
      return p;
  throw std::runtime_error("unknown LEF pin " + name);
}
Shape place(Shape r, const string &o, Point at, int w, int h) {
  auto transform = [&](int x, int y) -> Point {
    if (o == "N")
      return {x, y};
    if (o == "S")
      return {w - x, h - y};
    if (o == "FN")
      return {w - x, y};
    if (o == "FS")
      return {x, h - y};
    if (o == "W")
      return {h - y, x};
    if (o == "E")
      return {y, w - x};
    if (o == "FW")
      return {y, x};
    if (o == "FE")
      return {h - y, w - x};
    throw std::runtime_error("unsupported DEF orientation " + o);
  };
  auto a = transform(r.x1, r.y1), b = transform(r.x2, r.y2);
  return {r.layer,
          at.x + std::min(a.x, b.x),
          at.y + std::min(a.y, b.y),
          at.x + std::max(a.x, b.x),
          at.y + std::max(a.y, b.y),
          r.clearance};
}
vector<Shape> polygon(const string &layer, const vector<Point> &pts) {
  if (pts.size() < 4)
    throw std::runtime_error("invalid rectilinear polygon on " + layer);
  std::set<int> rows;
  vector<Shape> result;
  for (size_t i = 0; i < pts.size(); ++i) {
    auto a = pts[i], b = pts[(i + 1) % pts.size()];
    if (a.x != b.x && a.y != b.y)
      throw std::runtime_error("non-Manhattan polygon on " + layer);
    rows.insert(a.y);
  }
  for (auto it = rows.begin(); std::next(it) != rows.end(); ++it) {
    int lo = *it, hi = *std::next(it);
    vector<int> xs;
    for (size_t i = 0; i < pts.size(); ++i) {
      auto a = pts[i], b = pts[(i + 1) % pts.size()];
      if (a.x == b.x && std::min(a.y, b.y) <= lo && std::max(a.y, b.y) >= hi)
        xs.push_back(a.x);
    }
    std::sort(xs.begin(), xs.end());
    if (xs.size() % 2)
      throw std::runtime_error("invalid polygon on " + layer);
    for (size_t j = 0; j < xs.size(); j += 2)
      if (xs[j] < xs[j + 1])
        result.push_back({layer, xs[j], lo, xs[j + 1], hi});
  }
  if (result.empty())
    throw std::runtime_error("empty polygon on " + layer);
  return result;
}
} // namespace brx::io
