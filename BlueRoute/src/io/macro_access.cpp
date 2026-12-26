// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/io/macro_access.hpp"
#include "brx/occupancy.hpp"
#include "brx/window_rules.hpp"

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
  // Stripe i is bins[i - first]. Stripes hold indices in insertion order.
  vector<vector<size_t>> bins;
  int first = 0;
  static constexpr int spanNm = 1024;

public:
  void add(int layer, Obstacle obstacle) {
    auto &s = obstacle.shape;
    bool horizontal = LI[layer].vert;
    int margin = max(6 * rule::halfWidth[layer], rule::corner[layer]) + s.clearance;
    int lo = (horizontal ? s.y1 : s.x1) - margin, hi = (horizontal ? s.y2 : s.x2) + margin;
    int a = lo / spanNm, b = hi / spanNm;
    if (bins.empty())
      first = a;
    if (a < first) {
      bins.insert(bins.begin(), first - a, {});
      first = a;
    }
    if (b - first >= int(bins.size()))
      bins.resize(b - first + 1);
    for (int i = a; i <= b; ++i)
      bins[i - first].push_back(shapes.size());
    shapes.push_back(move(obstacle));
  }
  template <class Test> bool clear(int layer, const Shape &wire, Test test) const {
    bool horizontal = LI[layer].vert;
    int lo = horizontal ? wire.y1 : wire.x1, hi = horizontal ? wire.y2 : wire.x2;
    for (int i = max(lo / spanNm, first); i <= hi / spanNm && i - first < int(bins.size()); ++i)
      for (auto index : bins[i - first])
        if (!test(shapes[index]))
          return false;
    return true;
  }
};
using Obstacles = map<string, ObstacleStripes>;
// A boundary pin shape of a placed macro.
using PinKey = tuple<const Component *, string, int, int, int, int>;
PinKey pinKey(const Component *cell, const Shape &s) { return {cell, s.layer, s.x1, s.y1, s.x2, s.y2}; }
// Pins of connected macro ports, each of which gets its own access.
set<PinKey> escapingPins;
// Short neighbour pins whose inner-tip check the current candidate waived.
vector<PinKey> waivedPins;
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
    // A lead beside a short pin (narrower than the keepout's eol width) whose
    // end is near the port's inner tip, on a layer with the deck's minimum
    // parallel run, gets an EOL keepout against that pin. The pin is no
    // longer short once its own lead extends it. In a dense boundary column
    // (fakeram, 24 nm pins at 48 nm pitch) every pin has such a neighbour, so
    // waive the check for an aligned pin of the same macro that belongs to a
    // connected port. connectMacroPorts then requires that pin to receive its
    // own lead.
    const int keep = rule::keepoutSide[l];
    if (innerTip != INT_MIN && rule::minimumOverlap(l) && side >= 0 && side <= keep &&
        rhi - rlo < rule::keepoutWidth[l] && innerTip >= rlo - keep && innerTip <= rhi + keep) {
      if (cell != p.cell || obs || (rlo != innerTip && rhi != innerTip) || !escapingPins.count(pinKey(cell, r)))
        return false;
      waivedPins.push_back(pinKey(cell, r));
    }
    int space = rule::fixedSideSpacing(l, min(r.x2 - r.x1, r.y2 - r.y1)) + r.clearance;
    // A wide-wire PRL table applies only to projecting edges. A port
    // leaving a macro corner can pass a diagonal, recessed PG pin.
    if (side >= 0 && along >= 0) {
      // The aperture and its lead form one conductor. At a row of
      // parallel boundary pins the crop at the macro edge is not a tip.
      int pinAlong =
          h ? max(portShape.x1 - r.x2, r.x1 - portShape.x2) : max(portShape.y1 - r.y2, r.y1 - portShape.y2);
      if (wire.layer == portShape.layer && pinAlong < 0 && side >= space)
        return true;
      int corner = rule::corner[l] + r.clearance;
      if (side < corner && along < corner)
        return false;
    } else if (along < 0 && side < space)
      return false;
    else if (side < 0) {
      // Facing ends overlap across the track: the PRL table applies as well
      // (a lead ending in line with a wide PG wire needs its wide spacing),
      // unless the lead's end faces the shape through its own port: then the
      // port's fixed end faces it.
      int wlo = h ? wire.x1 : wire.y1, whi = h ? wire.x2 : wire.y2;
      int plo = h ? portShape.x1 : portShape.y1, phi = h ? portShape.x2 : portShape.y2;
      int pside = h ? max(wire.y1 - portShape.y2, portShape.y1 - wire.y2)
                    : max(wire.x1 - portShape.x2, portShape.x1 - wire.x2);
      bool beyond = rlo >= whi ? plo <= whi && phi > whi : phi >= wlo && plo < wlo;
      bool throughPort = wire.layer == portShape.layer && pside < 0 && beyond;
      if (along < (throughPort ? gap + r.clearance : max(gap + r.clearance, space)))
        return false;
    }
    return true;
  });
}
// A via entirely enclosed by the PORT can escape through the adjacent layer
// even when the macro blocks the entire pin layer.
bool throughPort(const MacroPort &port, const Shape &s, int layer) {
  bool horizontal = LI[layer].vert;
  int crossLo = horizontal ? s.y1 : s.x1, crossHi = horizontal ? s.y2 : s.x2;
  int alongLo = horizontal ? s.x1 : s.y1, alongHi = horizontal ? s.x2 : s.y2;
  // Below a FLUSH cut, prefer the layer beneath over the flush landing layer.
  const int preferred = layer == FLUSH - 1 ? layer - 1 : layer + 1;
  for (int next : {preferred, 2 * layer - preferred}) {
    if (next < 0 || next >= NL)
      continue;
    int cut = max(layer, next);
    int pad = layer < next ? rule::lowerPad[cut] : rule::upperPad[cut];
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
// A pin's exit is claimed before later pins' leads exist, and a later lead
// is installed as fixed metal: a lead is mandatory and a claim is not. After
// each port's access (boundary lead, through-port cut or enclosed M4 via),
// every other net's claim whose footprint that geometry overlaps is
// released and made again at once against the board with it, or dropped.
// The footprint is every interval the claim holds: its crossing, its
// landing and the wide landings of its provisional cut
// (macroExitOverlapped reads the occupancy, so a lead's off-track
// projection onto neighbouring tracks counts). Claims are binned by their
// provisional cut together with the cut each claimed lead arrived through.
// The bins only pick the claims near the new geometry.
map<pair<int, int>, Via> arrivals;
map<pair<int, int>, vector<pair<int, int>>> claimBins;
int claimBin = 1, claimMargin = 0;
void noteClaim(int net, int terminal, Via arrival) {
  arrivals[{net, terminal}] = arrival;
  auto [k, x, y] = NETS[net].terms[terminal].macroExit;
  if (k >= 0)
    claimBins[{x / claimBin, y / claimBin}].push_back({net, terminal});
}
// Move the other nets' claims that net's geometry added since the counts
// in `before` (leads, lead cuts, landings) now overlaps.
void displaceClaims(int net, array<size_t, 3> before) {
  const auto &n = NETS[net];
  int x1 = INT_MAX, y1 = INT_MAX, x2 = INT_MIN, y2 = INT_MIN;
  auto cover = [&](int l, int t, int a, int b) {
    int xa = LI[l].vert ? t : a, xb = LI[l].vert ? t : b, ya = LI[l].vert ? a : t, yb = LI[l].vert ? b : t;
    x1 = min(x1, xa), x2 = max(x2, xb), y1 = min(y1, ya), y2 = max(y2, yb);
  };
  for (size_t i = before[0]; i < n.leads.size(); ++i)
    cover(n.leads[i].L, n.leads[i].t, n.leads[i].a, n.leads[i].b);
  for (size_t i = before[1]; i < n.leadCuts.size(); ++i)
    x1 = min(x1, n.leadCuts[i].x), x2 = max(x2, n.leadCuts[i].x), y1 = min(y1, n.leadCuts[i].y),
    y2 = max(y2, n.leadCuts[i].y);
  for (size_t i = before[2]; i < n.accessLandings.size(); ++i)
    cover(n.accessLandings[i].L, n.accessLandings[i].t, n.accessLandings[i].a, n.accessLandings[i].b);
  if (x1 > x2)
    return;
  vector<pair<int, int>> near;
  for (int i = (x1 - claimMargin) / claimBin; i <= (x2 + claimMargin) / claimBin; ++i)
    for (int j = (y1 - claimMargin) / claimBin; j <= (y2 + claimMargin) / claimBin; ++j)
      if (auto it = claimBins.find({i, j}); it != claimBins.end())
        for (auto c : it->second)
          if (c.first != net)
            near.push_back(c);
  sort(near.begin(), near.end());
  near.erase(unique(near.begin(), near.end()), near.end());
  for (auto [owner, terminal] : near) {
    auto &t = NETS[owner].terms[terminal];
    auto [k, x, y] = t.macroExit;
    if (k < 0 || !macroExitOverlapped(owner, t))
      continue;
    auto &v = claimBins[{x / claimBin, y / claimBin}];
    v.erase(find(v.begin(), v.end(), pair<int, int>{owner, terminal}));
    releaseMacroExit(owner, t);
    if (reserveMacroExit(owner, t, arrivals[{owner, terminal}]))
      noteClaim(owner, terminal, arrivals[{owner, terminal}]);
  }
}
// A crossing at `col` on layer cross, off a lead at `at` on layer l, may
// land on any track of l within four pitches (reserveMacroExit's targets)
// that is free there. Whether the landing on one of them faces a lead tip.
template <class Dead> bool deadApproach(int net, int l, int cross, int col, int at, Dead &&dead) {
  if (l < 0 || l >= NL || !rule::corner[l] || abs(cross - l) != 1)
    return false;
  int k = max(l, cross), pad = (l < cross ? rule::lowerPad[k] : rule::upperPad[k]) * KS;
  for (int q = trackCeil(l, at - 4 * LI[l].tp); onTrack(l, q) && q <= at + 4 * LI[l].tp; q = trackStep(l, q, 1))
    if (OCC[l].isFree(q, col - pad, col + pad, net) && dead(q, pad))
      return true;
  return false;
}
// Whether lead `wire` of net puts a tip (on a track within the
// convex-corner spacing of its edges, beyond its reach) before a landing an
// approach of another net's claimed crossing may use.
bool killsApproach(int net, const Shape &wire) {
  auto f = fixedSpan(wire, false);
  int l = f.l;
  if (l < 0 || !rule::corner[l])
    return false;
  const int tip = LI[l].ext + rule::corner[l] * KS;
  int x1 = LI[l].vert ? f.c1 : f.a, x2 = LI[l].vert ? f.c2 : f.b, y1 = LI[l].vert ? f.a : f.c1,
      y2 = LI[l].vert ? f.b : f.c2;
  vector<pair<int, int>> near;
  for (int i = (x1 - claimMargin) / claimBin; i <= (x2 + claimMargin) / claimBin; ++i)
    for (int j = (y1 - claimMargin) / claimBin; j <= (y2 + claimMargin) / claimBin; ++j)
      if (auto it = claimBins.find({i, j}); it != claimBins.end())
        for (auto c : it->second)
          if (c.first != net)
            near.push_back(c);
  sort(near.begin(), near.end());
  near.erase(unique(near.begin(), near.end()), near.end());
  const vector<int> low{f.a}, high{f.b};
  for (auto [owner, terminal] : near) {
    const auto &t = NETS[owner].terms[terminal];
    if (t.macroExit[0] < 0)
      continue;
    if (deadApproach(owner, l, t.ioL, t.iot, t.ioa, [&](int q, int pad) {
          bool reach = q > f.c1 - f.reach && q < f.c2 + f.reach, tips = q > f.c1 - tip && q < f.c2 + tip;
          return tips && !reach && approachDead(l, q, t.iot, pad, low, high) && !approachDead(l, q, t.iot, pad);
        }))
      return true;
  }
  return false;
}
// Waived neighbour pins, each with the pin whose lead relied on it, and the
// pins that received an outward lead.
vector<pair<PinKey, PinKey>> relied;
set<PinKey> extended;
bool escape(const MacroPort &p, const Shape &s, int l, int next, Obstacles &obstacles) {
  if (next < 0 || next >= NL)
    return false;
  const bool horizontal = LI[l].vert;
  const int k = max(l, next);
  const int w = LI[l].ext / KS, pad = l < next ? rule::lowerPad[k] : rule::upperPad[k];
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
      int length = max(pad, rule::minLength[l] - pinLength - pad);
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
        waivedPins.clear();
        if (!clear(obstacles, l, outside, s, p, LI[l].S / KS, true, normal ? (dir < 0 ? hi : lo) : INT_MIN))
          break;
        const int along = track * KS;
        // OpenROAD's checker sees a via whose opposite-layer pad meets a
        // worker window without the wire around its landing (exposedLandings).
        // The lead's landing then faces the block on its own: its end keeps
        // the block's side spacing (the PRL row of the block's width).
        if (useVia && normal) {
          int other = l < next ? rule::upperPad[k] : rule::lowerPad[k];
          int gap = dir < 0 ? lo - (dest + pad) : (dest - pad) - hi;
          int need = rule::fixedSideSpacing(l, min(p.boundary.x2 - p.boundary.x1, p.boundary.y2 - p.boundary.y1));
          if (gap < need && boundarySide(track, rule::halfWidth[l], other, LI[l].vert))
            continue;
        }
        optional<Seg> landing;
        if (useVia) {
          landing = fitMacroLanding(p.net, next, col, along);
          if (CUT[k].check(x, y, p.net) < 0 || !landing)
            continue;
        } else if (!OCC[l].isFree(along, col - LI[l].pad, col + LI[l].pad, p.net))
          continue;
        // A claimed crossing keeps a legal line end on each approach, its
        // own and those of the claims near this lead.
        if (!preference && useVia &&
            (deadApproach(p.net, l, next, col, along, [&](int q, int pad) { return approachDead(l, q, col, pad); }) ||
             killsApproach(p.net, wire)))
          continue;
        t.macroPort = true;
        t.ioL = useVia ? next : l;
        t.iot = useVia ? col : along;
        t.ioa = useVia ? along : col;
        if (!preference && !reserveMacroExit(p.net, t, {k, x, y}))
          continue;
        if (!preference)
          noteClaim(p.net, p.terminal, {k, x, y});
        n.leads.push_back({l, along, a * KS, b * KS});
        for (auto &pin : waivedPins)
          relied.emplace_back(pin, pinKey(p.cell, s));
        if (normal)
          extended.insert(pinKey(p.cell, s));
        if (useVia) {
          n.leadCuts.push_back({k, x, y});
          CUT[k].add(x, y, p.net);
          t.needsLanding = true;
          installMacroLanding(p.net, *landing);
        }
        // Only the lead's own track belongs to the net: off-track metal
        // keeps even the net's own wires spaced (a wire on a track the lead
        // reaches would merge with it into one non-rectangular polygon).
        installFixed(wire, p.net, false, along);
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
      if (routingLayer(s.layer) >= 0)
        board[s.layer];
  // Pins on routing layer 2 may descend through an enclosed cut to layer 1.
  if (NL > 2 && board.count(LI[2].name))
    board[LI[1].name];
  // Each layer indexes its own obstacles in the serial order. A large die
  // has millions of fixed shapes: compare the layer name, no map lookup.
  vector<pair<const string *, ObstacleStripes *>> layers;
  for (auto &[name, stripes] : board)
    layers.push_back({&name, &stripes});
  vector<const Master *> masters(d.cells.size());
#pragma omp parallel for schedule(static)
  for (size_t i = 0; i < d.cells.size(); ++i)
    masters[i] = &lib.masters.at(d.cells[i].master);
#pragma omp parallel for schedule(dynamic, 1)
  for (size_t task = 0; task < layers.size(); ++task) {
    auto [name, stripes] = layers[task];
    int l = routingLayer(*name);
    auto mine = [&](const Shape &s) { return s.layer == *name; };
    for (auto &s : d.fixed)
      if (mine(s))
        stripes->add(l, {s, nullptr, false});
    for (auto &p : d.ports)
      for (auto &s : p.shapes)
        if (mine(s))
          stripes->add(l, {s, nullptr, false});
    for (size_t i = 0; i < d.cells.size(); ++i) {
      const auto &c = d.cells[i];
      const auto &m = *masters[i];
      auto shape = [&](const Shape &s, bool obs) {
        if (mine(s))
          stripes->add(l, {place(s, c.orient, c.at, m.width, m.height), &c, obs});
      };
      for (auto &s : m.obs)
        shape(s, true);
      for (auto &pin : m.pins)
        for (auto &s : pin.shapes)
          shape(s, false);
    }
  }
  escapingPins.clear();
  relied.clear();
  extended.clear();
  arrivals.clear();
  claimBins.clear();
  // A claim reaches four pitches from its lead's end; a fixed lead
  // rectangle, a cut's wide landings and a landing reach a few pitches across.
  int pitch = 0;
  for (int l = 0; l < NL; ++l)
    pitch = max(pitch, LI[l].tp + LI[l].S + LI[l].pad + rule::minLength[l] * KS);
  claimMargin = 8 * pitch;
  claimBin = max(1, 4 * pitch);
  for (const auto &p : ports)
    for (auto &s : p.shapes)
      escapingPins.insert(pinKey(p.cell, s));
  for (const auto &p : ports) {
    const auto &own = NETS[p.net];
    array<size_t, 3> before{own.leads.size(), own.leadCuts.size(), own.accessLandings.size()};
    bool ok = false;
    for (auto &s : p.shapes)
      for (int l = 0; l < NL && !ok; ++l)
        if (s.layer == LI[l].name) {
          const int next = l == FLUSH - 1 ? l - 1 : l + 1;
          ok = throughPort(p, s, l) || escape(p, s, l, next, board);
          if (!ok && l == 2) {
            ok = enclosedM4Access(
                p, s, [&](const Shape &metal) { return clear(board, 1, metal, s, p, LI[1].S / KS, false); });
            if (ok) {
              auto row = NETS[p.net].leads.back();
              const int h = rule::halfWidth[1];
              board[LI[1].name].add(
                  1, {{LI[1].name, row.t / KS - h, row.a / KS - h, row.t / KS + h, row.b / KS + h}, nullptr, false});
            }
          }
          if (!ok)
            ok = escape(p, s, l, 2 * l - next, board);
        }
    if (!ok)
      throw runtime_error("no free boundary escape on " + p.cell->name + " for " + NETS[p.net].name);
    displaceClaims(p.net, before);
  }
  // displaceClaims looks only at the claims binned near each port's new
  // geometry. Any claim still overlapped after the last port (none on the
  // designs and tests so far) is released here and made again, in port order.
  vector<const MacroPort *> moved;
  for (const auto &p : ports) {
    auto &t = NETS[p.net].terms[p.terminal];
    if (t.macroExit[0] >= 0 && macroExitOverlapped(p.net, t)) {
      releaseMacroExit(p.net, t);
      moved.push_back(&p);
    }
  }
  for (auto p : moved) {
    auto &t = NETS[p->net].terms[p->terminal];
    if (t.macroExit[0] < 0)
      reserveMacroExit(p->net, t, arrivals[{p->net, p->terminal}]);
  }
  arrivals.clear();
  claimBins.clear();
  for (auto &[pin, user] : relied)
    if (!extended.count(pin))
      throw runtime_error("boundary escape on " + get<0>(user)->name + " leaves the short " + get<1>(pin) +
                          " pin at (" + to_string(get<2>(pin)) + " " + to_string(get<3>(pin)) +
                          ") without its own lead beside the new line end");
}
} // namespace brx::io
