// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/io/macro_access.hpp"
#include "brx/occupancy.hpp"

namespace brx::io {
namespace {
struct Obstacle {
  Shape shape;
  const Component *cell;
  bool obstruction;
};
// Boundary leads are one track wide. Index obstacles by perpendicular
// coordinate, including the largest rule clearance that could reach a lead.
class ObstacleStripes {
  vector<Obstacle> shapes;
  map<int, vector<size_t>> bins;
  static constexpr int spanNm = 1024;

public:
  void add(int layer, Obstacle obstacle) {
    auto &s = obstacle.shape;
    bool horizontal = LI[layer].vert;
    int margin = max(6 * asap7::halfWidthNm[layer], asap7::cornerNm[layer]) + s.clearance;
    int lo = (horizontal ? s.y1 : s.x1) - margin, hi = (horizontal ? s.y2 : s.x2) + margin;
    for (int i = lo / spanNm; i <= hi / spanNm; ++i)
      bins[i].push_back(shapes.size());
    shapes.push_back(move(obstacle));
  }
  template <class Test> bool clear(int layer, const Shape &wire, Test test) const {
    bool horizontal = LI[layer].vert;
    int lo = horizontal ? wire.y1 : wire.x1, hi = horizontal ? wire.y2 : wire.x2;
    for (int i = lo / spanNm; i <= hi / spanNm; ++i) {
      auto it = bins.find(i);
      if (it != bins.end())
        for (auto index : it->second)
          if (!test(shapes[index]))
            return false;
    }
    return true;
  }
};
using Obstacles = map<string, ObstacleStripes>;
bool clear(const Obstacles &obstacles, int l, Shape wire, const Shape &portShape, const MacroPort &p, int gap,
           bool aperture = true, int innerTip = INT_MIN) {
  return obstacles.at(wire.layer).clear(l, wire, [&](const Obstacle &obstacle) {
    const auto &[r, cell, obs] = obstacle;
    if (aperture && cell == p.cell && obs && r.x1 >= p.boundary.x1 && r.x2 <= p.boundary.x2 &&
        r.y1 >= p.boundary.y1 && r.y2 <= p.boundary.y2)
      return true;
    if (cell == p.cell && any_of(p.shapes.begin(), p.shapes.end(), [&](const Shape &s) {
          return tie(s.layer, s.x1, s.y1, s.x2, s.y2) == tie(r.layer, r.x1, r.y1, r.x2, r.y2);
        }))
      return true;

    const bool h = LI[l].vert;
    int dx = max(wire.x1 - r.x2, r.x1 - wire.x2), dy = max(wire.y1 - r.y2, r.y1 - wire.y2);
    int side = h ? dy : dx, along = h ? dx : dy;
    int rlo = h ? r.x1 : r.y1, rhi = h ? r.x2 : r.y2;
    if (innerTip != INT_MIN && (l == 2 || l == 3) && side >= 0 && side <= 24 && rhi - rlo < 25 &&
        innerTip >= rlo - 24 && innerTip <= rhi + 24)
      return false;
    int space = asap7::fixedSideSpacingNm(l, min(r.x2 - r.x1, r.y2 - r.y1)) + r.clearance;
    // A wide-wire PRL table applies only to projecting edges. A port
    // leaving a macro corner can pass a diagonal, recessed PG pin.
    if (side >= 0 && along >= 0) {
      // The aperture and its lead form one conductor. At a row of
      // parallel boundary pins the crop at the macro edge is not a tip.
      int pinAlong =
          h ? max(portShape.x1 - r.x2, r.x1 - portShape.x2) : max(portShape.y1 - r.y2, r.y1 - portShape.y2);
      if (wire.layer == portShape.layer && pinAlong < 0 && side >= space)
        return true;
      int corner = asap7::cornerNm[l] + r.clearance;
      if (side < corner && along < corner)
        return false;
    } else if ((along < 0 && side < space) || (side < 0 && along < gap + r.clearance))
      return false;
    return true;
  });
}
// A via entirely enclosed by the PORT can escape through the adjacent layer
// even when the macro blocks the entire pin layer.
bool throughPort(const MacroPort &port, const Shape &s, int layer) {
  bool horizontal = LI[layer].vert;
  int crossLo = horizontal ? s.y1 : s.x1, crossHi = horizontal ? s.y2 : s.x2;
  int alongLo = horizontal ? s.x1 : s.y1, alongHi = horizontal ? s.x2 : s.y2;
  const int preferred = layer == 3 ? layer - 1 : layer + 1;
  for (int next : {preferred, 2 * layer - preferred}) {
    if (next < 0 || next >= NL)
      continue;
    int cut = max(layer, next);
    int pad = layer < next ? asap7::lowerPadNm[cut] : asap7::upperPadNm[cut];
    for (int track = trackCeil(layer, crossLo * KS + LI[layer].ext);
         onTrack(layer, track) && track + LI[layer].ext <= crossHi * KS; track = trackStep(layer, track, 1)) {
      for (int col = trackCeil(next, (alongLo + pad) * KS); onTrack(next, col) && col <= (alongHi - pad) * KS;
           col = trackStep(next, col, 1)) {
        int x = horizontal ? track : col, y = horizontal ? col : track;
        auto landing = fitMacroLanding(port.net, next, col, track);
        if (CUT[cut].check(x, y, port.net) < 0 || !landing)
          continue;
        auto &n = NETS[port.net];
        auto &t = n.terms[port.terminal];
        t.macroPort = true;
        t.ioL = next;
        t.iot = col;
        t.ioa = track;
        n.leadCuts.push_back({cut, x, y});
        CUT[cut].add(x, y, port.net);
        t.needsLanding = true;
        installMacroLanding(port.net, *landing);
        return true;
      }
    }
  }
  return false;
}
bool escape(const MacroPort &p, const Shape &s, int l, int next, Obstacles &obstacles) {
  if (next < 0 || next >= NL)
    return false;
  const bool horizontal = LI[l].vert;
  const int k = max(l, next);
  const int w = LI[l].ext / KS, pad = l < next ? asap7::lowerPadNm[k] : asap7::upperPadNm[k];
  int lo = horizontal ? s.x1 : s.y1, hi = horizontal ? s.x2 : s.y2;
  int sideLo = horizontal ? p.boundary.x1 : p.boundary.y1,
      sideHi = horizontal ? p.boundary.x2 : p.boundary.y2;
  int crossLo = horizontal ? s.y1 : s.x1, crossHi = horizontal ? s.y2 : s.x2;
  int outerLo = horizontal ? p.boundary.y1 : p.boundary.x1,
      outerHi = horizontal ? p.boundary.y2 : p.boundary.x2;
  if (hi - lo < 2 * w || crossHi - crossLo < 2 * w)
    return false;
  int normal = lo == sideLo ? -1 : hi == sideHi ? 1 : 0;
  int sideways = crossLo == outerLo ? -1 : crossHi == outerHi ? 1 : 0;
  // A default-width lead out of a wider PORT creates an illegal T on
  // RECTONLY layers. An enclosed via is tested before this procedure.
  if (normal && crossHi - crossLo != 2 * w)
    return false;
  if (!normal && !sideways)
    return false;
  int track = normal ? (crossLo + crossHi) / 2 : sideways < 0 ? crossLo - w : crossHi + w;
  int source = normal ? (normal < 0 ? lo + w : hi - w) : (lo + hi) / 2;
  auto &n = NETS[p.net];
  auto &t = n.terms[p.terminal];
  // A block pin on a track still needs an exit beyond its boundary.
  // Claim a crossing and enough next-layer room for one legal landing
  // while the board contains only fixed geometry and earlier pin claims.
  for (int preference : {0, 1, 2}) {
    bool useVia = preference < 2;
    if (!useVia && !onTrack(l, track * KS))
      continue;
    for (int dir : {-1, 1}) {
      if (normal && dir != normal)
        continue;
      int edge = normal ? (dir < 0 ? lo : hi) : source;
      // Existing pin metal participates in the minimum-area polygon.
      int pinLength = normal ? 2 * w : w;
      int length = max(pad, asap7::minLengthNm[l] - pinLength - pad);
      if (normal && onTrack(l, track * KS))
        length = max(length, (3 * LI[l].w + LI[l].S + LI[l].pad) / KS);
      int first = (edge + dir * length) * KS;
      for (int col = dir < 0 ? trackFloor(next, first) : trackCeil(next, first); onTrack(next, col);
           col = trackStep(next, col, dir)) {
        int dest = col / KS, a = min(source, dest), b = max(source, dest);
        int x = (horizontal ? track : dest) * KS, y = (horizontal ? dest : track) * KS;
        // Preserve the declared pin aperture and test the actual line end and via enclosure.
        int start = min(a - w, dest - pad), end = max(b + w, dest + pad);
        Shape wire = horizontal ? Shape{s.layer, start, track - w, end, track + w}
                                : Shape{s.layer, track - w, start, track + w, end};
        if (wire.x1 < 0 || wire.y1 < 0 || wire.x2 > DIEY / KS || wire.y2 > DIEX / KS)
          break;
        Shape outside = wire;
        if (normal && horizontal) {
          if (dir < 0)
            outside.x2 = edge;
          else
            outside.x1 = edge;
        }
        if (normal && !horizontal) {
          if (dir < 0)
            outside.y2 = edge;
          else
            outside.y1 = edge;
        }
        if (!clear(obstacles, l, outside, s, p, LI[l].S / KS, true, normal ? (dir < 0 ? hi : lo) : INT_MIN))
          break;
        const int along = track * KS;
        optional<Seg> landing;
        if (useVia) {
          landing = fitMacroLanding(p.net, next, col, along);
          if (CUT[k].check(x, y, p.net) < 0 || !landing)
            continue;
        } else if (!OCC[l].isFree(along, col - LI[l].pad, col + LI[l].pad, p.net))
          continue;
        t.macroPort = true;
        t.ioL = useVia ? next : l;
        t.iot = useVia ? col : along;
        t.ioa = useVia ? along : col;
        if (!preference && !reserveMacroExit(p.net, t, {k, x, y}))
          continue;
        n.leads.push_back({l, along, a * KS, b * KS});
        if (useVia) {
          n.leadCuts.push_back({k, x, y});
          CUT[k].add(x, y, p.net);
          t.needsLanding = true;
          installMacroLanding(p.net, *landing);
        }
        installFixed(wire, p.net, false);
        obstacles[s.layer].add(l, {wire, nullptr, false});
        return true;
      }
    }
  }
  return false;
}
} // namespace
void connectMacroPorts(const vector<MacroPort> &ports, const Library &lib, const Design &d) {
  if (ports.empty())
    return;
  Obstacles board;
  for (const auto &p : ports)
    for (auto &s : p.shapes)
      if (s.layer.size() == 2 && s.layer[0] == 'M' && s.layer[1] >= '2' && s.layer[1] <= '7')
        board[s.layer];
  if (board.count("M4"))
    board["M3"];
  auto add = [&](Shape s, const Component *cell, bool obs) {
    if (board.count(s.layer))
      board[s.layer].add(s.layer[1] - '2', {s, cell, obs});
  };
  for (auto &s : d.fixed)
    add(s, nullptr, false);
  for (auto &p : d.ports)
    for (auto &s : p.shapes)
      add(s, nullptr, false);
  for (auto &c : d.cells) {
    const auto &m = lib.masters.at(c.master);
    auto shape = [&](const Shape &s, bool obs) {
      if (board.count(s.layer))
        add(place(s, c.orient, c.at, m.width, m.height), &c, obs);
    };
    for (auto &s : m.obs)
      shape(s, true);
    for (auto &pin : m.pins)
      for (auto &s : pin.shapes)
        shape(s, false);
  }
  for (const auto &p : ports) {
    bool ok = false;
    for (auto &s : p.shapes)
      for (int l = 0; l < NL && !ok; ++l)
        if (s.layer == LI[l].name) {
          const int next = l == 3 ? l - 1 : l + 1;
          ok = throughPort(p, s, l) || escape(p, s, l, next, board);
          if (!ok && l == 2) {
            ok = enclosedM4Access(
                p, s, [&](const Shape &metal) { return clear(board, 1, metal, s, p, LI[1].S / KS, false); });
            if (ok) {
              auto row = NETS[p.net].leads.back();
              board["M3"].add(
                  1,
                  {{"M3", row.t / KS - 9, row.a / KS - 9, row.t / KS + 9, row.b / KS + 9}, nullptr, false});
            }
          }
          if (!ok)
            ok = escape(p, s, l, 2 * l - next, board);
        }
    if (!ok)
      throw runtime_error("no free boundary escape on " + p.cell->name + " for " + NETS[p.net].name);
  }
}
} // namespace brx::io
