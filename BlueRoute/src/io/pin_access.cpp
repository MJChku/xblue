// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/io/board_input.hpp"
namespace brx::io {
namespace {
struct Box {
  int x1, y1, x2, y2;
};
// The pin-layer rectangles among a pin's shapes, in order.
vector<Box> pinBoxes(const vector<Shape> &shapes) {
  vector<Box> out;
  for (const auto &s : shapes)
    if (physicalLayer(s.layer) == 0)
      out.push_back({s.x1, s.y1, s.x2, s.y2});
  return out;
}
bool covers(const vector<Box> &pin, int x, int y, int across = PIN.padHalf, int along = rule::lowerPad[0]) {
  // Sweep vertical slabs of the pin cut's lower pad; each slab must be
  // covered continuously in y by the union of the pin-layer rectangles.
  int left = x - across, right = x + across;
  while (left < right) {
    int next = right;
    for (const auto &s : pin) {
      if (s.x1 > left)
        next = min(next, s.x1);
      if (s.x2 > left)
        next = min(next, s.x2);
    }
    int low = y - along;
    while (low < y + along) {
      int high = low;
      for (const auto &s : pin)
        if (s.x1 <= left && s.x2 >= next && s.y1 <= low)
          high = max(high, s.y2);
      if (high == low)
        return false;
      low = high;
    }
    left = next;
  }
  return true;
}
} // namespace
vector<Cand> accessPoints(const vector<Shape> &shapes) {
  vector<Cand> acc;
  // Pin-layer pads of the lowest cut, and routing-layer-0 pins entered
  // through the next cut.
  const int across = PIN.padHalf, along = rule::lowerPad[0], width0 = LI[0].w / KS, half0 = LI[0].ext / KS,
            pad1 = rule::lowerPad[1];
  auto columns = [&](int lo, int hi, auto fn) {
    auto it = TRK[1].begin() + lowerTrackIndex(1, lo * KS);
    for (; it != TRK[1].end() && *it <= hi * KS; ++it)
      fn(*it / KS);
  };
  const auto pin = pinBoxes(shapes);
  set<int> rows;
  for (const auto &s : pin) {
    int lo = (s.y1 - along) * KS, hi = (s.y2 + along) * KS;
    for (auto t = TRK[0].begin() + lowerTrackIndex(0, lo); t != TRK[0].end() && *t <= hi; ++t)
      rows.insert(*t / KS);
  }
  for (int y : rows) {
    set<int> xs;
    for (auto &s : pin)
      if (s.x2 - s.x1 >= 2 * across && s.y1 <= y + along && s.y2 >= y - along) {
        xs.insert(snapGrid((s.x1 + s.x2 + 1) / 2));
        columns(s.x1 + across, s.x2 - across, [&](int x) { xs.insert(x); });
      }
    for (int x : xs)
      if (covers(pin, x, y))
        acc.push_back({y * KS, x * KS, 0});
  }
  for (auto &s : shapes)
    if (routingLayer(s.layer) == 0 && s.y2 - s.y1 == width0) {
      for (int track = trackCeil(0, (s.y1 + half0) * KS); onTrack(0, track) && track <= (s.y2 - half0) * KS;
           track = trackStep(0, track, 1)) {
        size_t before = acc.size();
        columns(s.x1 + pad1, s.x2 - pad1, [&](int x) { acc.push_back({track, x * KS, 2}); });
        // A native M2 pin can enter its escape stub at an off-column
        // point. Only the subsequent M2/M3 cut must be on an M3 column.
        if (acc.size() == before)
          acc.push_back({track, snapGrid(s.x1 + (s.x2 - s.x1) / 2) * KS, 2});
      }
    }
  return acc;
}
namespace {
long long squaredGap(int ax1, int ay1, int ax2, int ay2, int bx1, int by1, int bx2, int by2) {
  long long dx = max({0, ax1 - bx2, bx1 - ax2}), dy = max({0, ay1 - by2, by1 - ay2});
  return dx * dx + dy * dy;
}
} // namespace
LayerShapes::LayerShapes(int spacing, int width, vector<pair<int, int>> rows, int diagonal)
    : spacing(spacing), width(width), reach(max(spacing, diagonal)), diagonal(diagonal), rows(std::move(rows)) {
  for (auto [w, s] : this->rows)
    reach = max(reach, s);
  // Fine bins of about eight layer-0 pitches (DEF units).
  int pitch = NL > 0 && LI[0].tp > 0 ? max(1, LI[0].tp / KS) : 64;
  fine = 4;
  while ((1 << fine) < 8 * pitch && fine < 20)
    ++fine;
  coarse = fine + 5;
}
// Spacing between two shapes: the row of the wider one at its longest run.
bool LayerShapes::spaced(const Shape &a, const Rect &b) const {
  int w = max(min(a.x2 - a.x1, a.y2 - a.y1), min(b.x2 - b.x1, b.y2 - b.y1));
  long long s = spacing;
  for (auto [rowWidth, rowSpacing] : rows)
    if (w > rowWidth)
      s = max<long long>(s, rowSpacing);
  if (diagonal && a.x1 + a.x2 != b.x1 + b.x2 && a.y1 + a.y2 != b.y1 + b.y2)
    s = max<long long>(s, diagonal);
  return squaredGap(a.x1, a.y1, a.x2, a.y2, b.x1, b.y1, b.x2, b.y2) >= s * s;
}
void LayerShapes::add(const Shape &s, int owner) {
  Rect r{s.x1, s.y1, s.x2, s.y2, owner};
  ++count[classOf(s.x1, s.y1, s.x2, s.y2)];
  bins(r, [&](const Key &k) { shards[shardOf(k)][k].push_back(r); });
}
void LayerShapes::addAll(const vector<vector<Rect>> &chunks) {
  // Stage (bin, rectangle) per chunk and shard, then fill each shard.
  vector<vector<vector<pair<Key, const Rect *>>>> staged(chunks.size(), vector<vector<pair<Key, const Rect *>>>(SHARDS));
  vector<array<long long, 4>> counts(chunks.size(), {0, 0, 0, 0});
#pragma omp parallel for schedule(dynamic, 1)
  for (size_t n = 0; n < chunks.size(); ++n)
    for (const Rect &r : chunks[n]) {
      ++counts[n][classOf(r.x1, r.y1, r.x2, r.y2)];
      bins(r, [&](const Key &k) { staged[n][shardOf(k)].push_back({k, &r}); });
    }
#pragma omp parallel for schedule(dynamic, 1)
  for (int s = 0; s < SHARDS; ++s)
    for (const auto &chunk : staged)
      for (const auto &[k, r] : chunk[s])
        shards[s][k].push_back(*r);
  for (const auto &c : counts)
    for (int i = 0; i < 4; ++i)
      count[i] += c[i];
}
void LayerShapes::remove(const Shape &s, int owner) {
  Rect r{s.x1, s.y1, s.x2, s.y2, owner};
  bool found = false;
  bins(r, [&](const Key &k) {
    auto &v = shards[shardOf(k)][k];
    for (size_t q = v.size(); q-- > 0;)
      if (v[q].owner == owner && v[q].x1 == s.x1 && v[q].y1 == s.y1 && v[q].x2 == s.x2 && v[q].y2 == s.y2) {
        v.erase(v.begin() + q);
        found = true;
        break;
      }
  });
  if (found)
    --count[classOf(s.x1, s.y1, s.x2, s.y2)];
}
bool LayerShapes::clear(const Shape &shape, int net) const {
  for (int c = 0; c < 4; ++c) {
    if (!count[c])
      continue;
    int sx = c & 1 ? coarse : fine, sy = c & 2 ? coarse : fine;
    for (int i = (shape.x1 - reach) >> sx; i <= (shape.x2 + reach) >> sx; ++i)
      for (int j = (shape.y1 - reach) >> sy; j <= (shape.y2 + reach) >> sy; ++j)
        if (Key k{c, i, j}; true)
          if (const auto &map = shards[shardOf(k)]; !map.empty())
            if (auto it = map.find(k); it != map.end())
          for (const auto &s : it->second) {
            // Farther than the largest spacing along either axis: spaced.
            if (s.x1 - shape.x2 >= reach || shape.x1 - s.x2 >= reach || s.y1 - shape.y2 >= reach ||
                shape.y1 - s.y2 >= reach || spaced(shape, s))
              continue;
            if (s.owner != net)
              return false;
            int dx = min(shape.x2, s.x2) - max(shape.x1, s.x1), dy = min(shape.y2, s.y2) - max(shape.y1, s.y1);
            if (dx <= 0 || dy <= 0 || max(dx, dy) < width)
              return false;
          }
  }
  return true;
}
namespace {
struct PadOption {
  long long outside;
  int y, x;
  bool alt; // through the alternative pin cut via
  Shape pad() const {
    int across = pinPadAcross(alt), along = pinPadAlong(alt);
    return {PIN.name, x - across, y - along, x + across, y + along};
  }
  Cand cand() const { return {y * KS, x * KS, 0, alt}; }
};
// Every pin cut pad touching the pin, least area outside it first. Where
// the alternative pin cut via serves ordinary access, its pads are options
// as well, also flush with an end of a pin rectangle.
vector<PadOption> padOptions(const vector<Shape> &shapes) {
  vector<PadOption> options;
  const auto pin = pinBoxes(shapes);
  for (bool alt : {false, true}) {
    if (alt && !alternatePinAccess())
      break;
    const int across = pinPadAcross(alt), along = pinPadAlong(alt);
    for (const auto &s : pin) {
      set<int> xs{snapGrid((s.x1 + s.x2 + 1) / 2)};
      if (alt && s.x2 - s.x1 >= 2 * across)
        for (int x : {s.x1 + across, s.x2 - across})
          xs.insert(GRID > 1 ? (x < (s.x1 + s.x2) / 2 ? (x + GRID - 1) / GRID * GRID : x / GRID * GRID) : x);
      auto column = TRK[1].begin() + lowerTrackIndex(1, (s.x1 - across + 1) * KS);
      for (; column != TRK[1].end() && *column < (s.x2 + across) * KS; ++column)
        if (*column % KS == 0)
          xs.insert(*column / KS);
      auto row = TRK[0].begin() + lowerTrackIndex(0, (s.y1 - along + 1) * KS);
      for (; row != TRK[0].end() && *row < (s.y2 + along) * KS; ++row) {
        if (*row % KS)
          continue;
        int y = *row / KS;
        for (int x : xs) {
          if (x - across >= s.x2 || x + across <= s.x1)
            continue;
          Box pad{x - across, y - along, x + across, y + along};
          long long outside = 1LL * (pad.x2 - pad.x1) * (pad.y2 - pad.y1);
          for (const auto &o : pin)
            outside -= 1LL * max(0, min(pad.x2, o.x2) - max(pad.x1, o.x1)) *
                       max(0, min(pad.y2, o.y2) - max(pad.y1, o.y1));
          options.push_back({max(0LL, outside), y, x, alt});
        }
      }
    }
  }
  sort(options.begin(), options.end(), [](const PadOption &a, const PadOption &b) {
    return tie(a.outside, a.y, a.x, a.alt) < tie(b.outside, b.y, b.x, b.alt);
  });
  options.erase(unique(options.begin(), options.end(),
                       [](const PadOption &a, const PadOption &b) {
                         return a.y == b.y && a.x == b.x && a.alt == b.alt;
                       }),
                options.end());
  return options;
}
// Legal options in order, one per cut position: the pad of either via with
// less area outside the pin (the default on a tie) where it is legal.
template <class Legal, class Take> void takeOptions(const vector<PadOption> &options, Legal legal, Take take) {
  set<pair<int, int>> taken;
  for (const auto &o : options) {
    if (taken.count({o.y, o.x}) || !legal(o))
      continue;
    taken.insert({o.y, o.x});
    if (!take(o))
      break;
  }
}
} // namespace
vector<Cand> protrudingAccess(const vector<Shape> &shapes, int net, LayerShapes &layer,
                              const function<bool(Cand)> &open) {
  // Keep a few pads; later nets' pads keep their spacing to all of them.
  constexpr size_t keep = 4;
  vector<Cand> acc;
  vector<Shape> kept;
  takeOptions(
      padOptions(shapes), [&](const PadOption &o) { return layer.clear(o.pad(), net) && open(o.cand()); },
      [&](const PadOption &o) {
        kept.push_back(o.pad());
        acc.push_back(o.cand());
        return acc.size() < keep;
      });
  for (const auto &pad : kept)
    layer.add(pad, net);
  return acc;
}
vector<Cand> spareAccess(const vector<Shape> &shapes, int net, const vector<Cand> &given, const LayerShapes &layer,
                         const function<bool(Cand)> &open) {
  constexpr size_t keep = 4;
  vector<Cand> acc;
  takeOptions(
      padOptions(shapes),
      [&](const PadOption &o) {
        return o.outside &&
               none_of(given.begin(), given.end(), [&](Cand a) { return a.x == o.y * KS && a.y == o.x * KS; }) &&
               layer.clear(o.pad(), net) && open(o.cand());
      },
      [&](const PadOption &o) {
        acc.push_back(o.cand());
        return acc.size() < keep;
      });
  return acc;
}
vector<OffTrackAccess> offTrackOptions(const vector<Shape> &shapes, int net, const Leads &state, size_t limit,
                                       bool lone) {
  const int half = rule::halfWidth[0], half1 = rule::halfWidth[1];
  const string &m0 = LI[0].name, &m1 = LI[1].name;
  struct Variant {
    int across, along, upperPad, upperCross;
  };
  vector<Variant> variants{{PIN.padHalf, rule::lowerPad[0], rule::upperPad[0], rule::upperCross[0]}};
  if (!ALT.name.empty())
    variants.push_back({ALT.padHalf, ALT.padAlong, ALT.upperPad, ALT.upperCross});
  // kind 0: cut on a routing-layer-0 track; 1: cut stacked under a cut of
  // the next layer on a routing-layer-1 track; 2: jog to the nearest track.
  struct Option {
    int kind;
    bool protrudes;
    bool open;
    int jog, reach, variant, y, x, track, side;
  };
  // A track wire runs from the cut to a routing-layer-1 column, where the
  // net continues upwards.
  // side -1/1: the nearest column at or below/above x; -2/2: the next one
  // out (a column at x counts as below).
  auto column = [](int x, int side) {
    int c = side < 0 ? trackFloor(1, x * KS) : trackCeil(1, x * KS + (side == 2 && onTrack(1, x * KS)));
    if (onTrack(1, c) && (side == -2 || (side == 2 && !onTrack(1, x * KS))))
      c = trackStep(1, c, side / 2);
    return onTrack(1, c) && c % KS == 0 ? c / KS : INT_MIN;
  };
  vector<Option> options;
  const auto pin = pinBoxes(shapes);
  int x1 = INT_MAX, y1 = INT_MAX, x2 = INT_MIN, y2 = INT_MIN;
  for (const auto &s : pin)
    x1 = min(x1, s.x1), y1 = min(y1, s.y1), x2 = max(x2, s.x2), y2 = max(y2, s.y2);
  if (x1 > x2)
    return {};
  auto onGrid = [](int v, int toward) {
    if (GRID <= 1 || v % GRID == 0)
      return v;
    return v < toward ? (v / GRID + 1) * GRID : v / GRID * GRID;
  };
  for (int variant = 0; variant < int(variants.size()); ++variant) {
    auto [across, along, upperPad, upperCross] = variants[variant];
    // Candidate cut centres: pad edges flush with rectangle edges, the pin
    // tracks (clamped into the pin, or not), rectangle centres and layer-1
    // columns.
    set<int> xs, ys, columns;
    for (const auto &s : pin) {
      int cx = (s.x1 + s.x2) / 2;
      for (int x : {s.x1 + across, s.x2 - across, cx})
        xs.insert(onGrid(x, cx));
      int cy = (s.y1 + s.y2) / 2;
      for (int y : {s.y1 + along, s.y2 - along, cy})
        ys.insert(onGrid(y, cy));
    }
    for (auto column = TRK[1].begin() + lowerTrackIndex(1, (x1 - across) * KS);
         column != TRK[1].end() && *column <= (x2 + across) * KS; ++column)
      if (*column % KS == 0) {
        xs.insert(*column / KS);
        columns.insert(*column / KS);
      }
    for (int i = max(0, lowerTrackIndex(0, (y1 - rule::pitch[0]) * KS));
         i < int(TRK[0].size()) && TRK[0][i] <= (y2 + rule::pitch[0]) * KS; ++i)
      if (TRK[0][i] % KS == 0) {
        ys.insert(onGrid(clamp(TRK[0][i] / KS, y1 + along, max(y1 + along, y2 - along)), (y1 + y2) / 2));
        ys.insert(TRK[0][i] / KS); // a pad on the track may stick out of the pin
      }
    for (int y : ys)
      for (int x : xs) {
        bool inside = covers(pin, x, y, across, along);
        Shape pad{PIN.name, x - across, y - along, x + across, y + along};
        // A pad sticking out of a pin rectangle joins it along a side at
        // least a minimum width long: every point of the union lies in a
        // rectangle of minimum width.
        bool touches = any_of(pin.begin(), pin.end(), [&](const Box &s) {
          int ox = min(pad.x2, s.x2) - max(pad.x1, s.x1), oy = min(pad.y2, s.y2) - max(pad.y1, s.y1);
          return ox > 0 && oy > 0 && max(ox, oy) >= PIN.width;
        });
        if (!inside && !touches)
          continue;
        bool onTrack0 = onTrack(0, y * KS);
        if (!onTrack0 && columns.count(x))
          for (int side : {0, -1, 1})
            options.push_back({1, !inside, false, 0, 0, variant, y, x, y, side});
        for (int track : {trackFloor(0, y * KS), trackCeil(0, y * KS)})
          if (onTrack(0, track) && track % KS == 0 && abs(track / KS - y) < rule::pitch[0])
            for (int side : {-1, 1, -2, 2})
              if (int c = column(x, side); c != INT_MIN && (side < 0 || c != x || side == 2))
                for (bool open : {false})
                  options.push_back({onTrack0 ? 0 : 2, !inside, open, abs(track / KS - y), abs(c - x), variant, y, x,
                                     track / KS, side});
      }
  }
  sort(options.begin(), options.end(), [](const Option &a, const Option &b) {
    bool aClosed = !a.open, bClosed = !b.open;
    return tie(a.kind, a.protrudes, aClosed, a.jog, a.reach, a.variant, a.y, a.x, a.track, a.side) <
           tie(b.kind, b.protrudes, bClosed, b.jog, b.reach, b.variant, b.y, b.x, b.track, b.side);
  });
  options.erase(unique(options.begin(), options.end(),
                       [](const Option &a, const Option &b) {
                         return tie(a.kind, a.open, a.variant, a.y, a.x, a.track, a.side) ==
                                tie(b.kind, b.open, b.variant, b.y, b.x, b.track, b.side);
                       }),
                options.end());
  // The access stub of the routed net carries the minimum area of an open
  // lead's track wire; a closed lead carries it itself and ends in a cut of
  // the next layer with a minimum-area lead there.
  const int wireHalf = rule::upperPad[0];
  int lead = max(2 * rule::upperPad[1], rule::minLength[1]);
  if (GRID > 1)
    lead = (lead + 2 * GRID - 1) / (2 * GRID) * (2 * GRID);
  vector<OffTrackAccess> result;
  // Cut positions under one lead route are near duplicates: keep a few, so
  // the options span more tracks and columns for a joint re-choice.
  map<tuple<int, int, int, int>, int> routes;
  for (const auto &o : options) {
    if (routes[{o.kind, o.track, o.kind == 1 ? o.x : column(o.x, o.side), o.side}] >= 2)
      continue;
    const auto &v = variants[o.variant];
    OffTrackAccess a;
    a.cutX = o.x;
    a.cutY = o.y;
    a.track = o.track;
    a.alternate = o.variant == 1;
    a.protrudes = o.protrudes;
    a.stacked = o.kind == 1;
    a.closed = !o.open;
    a.landing = {m0, o.x - v.upperPad, o.y - v.upperCross, o.x + v.upperPad, o.y + v.upperCross};
    a.cut = {cutLayerName[0], o.x - cutHalfX[0], o.y - cutHalfY[0], o.x + cutHalfX[0], o.y + cutHalfY[0]};
    a.pad = {PIN.name, o.x - v.across, o.y - v.along, o.x + v.across, o.y + v.along};
    if (a.stacked) {
      // The jog field holds a minimum-area routing-layer-0 wire under both
      // cuts; the wire, the lead on layer 1.
      a.landing1 = {m0, o.x - rule::lowerPad[1], o.y - rule::lowerCross[1], o.x + rule::lowerPad[1], o.y + rule::lowerCross[1]};
      int along0 = max({v.upperPad, rule::lowerPad[1], (rule::minLength[0] + 1) / 2});
      if (GRID > 1)
        along0 = (along0 + GRID - 1) / GRID * GRID;
      a.jog = {m0, o.x - along0, o.y - half, o.x + along0, o.y + half};
      a.cut1 = {cutLayerName[1], o.x - cutHalfX[1], o.y - cutHalfY[1], o.x + cutHalfX[1], o.y + cutHalfY[1]};
      int pad = rule::upperPad[1];
      int lo = o.side < 0 ? o.y + pad - lead : o.side > 0 ? o.y - pad : o.y - lead / 2, hi = lo + lead;
      // The lead reaches a routing-layer-0 track where a cut of the next
      // layer clears the stacked one: the routed net can leave from there.
      auto exitTrack = [&](int dir) {
        for (int t = dir < 0 ? trackFloor(0, o.y * KS) : trackCeil(0, o.y * KS); onTrack(0, t); t = trackStep(0, t, dir))
          if (t % KS == 0 && !rule::cutConflict(1, t - o.y * KS, 0))
            return t / KS;
        return INT_MIN;
      };
      int below = exitTrack(-1), above = exitTrack(1);
      if (o.side < 0 && below != INT_MIN)
        lo = min(lo, below - pad);
      else if (o.side > 0 && above != INT_MIN)
        hi = max(hi, above + pad);
      else if (o.side == 0 && (below == INT_MIN || below - pad < lo) && (above == INT_MIN || above + pad > hi))
        continue;
      a.wire = {m1, o.x - half1, lo, o.x + half1, hi};
      if (lo < 0 || hi * KS > (LI[1].vert ? DIEY : DIEX))
        continue;
    } else {
      // The jog is as wide as the cut landing along the track: a narrower
      // jog leaves a same-net notch between the landing and the track wire.
      int jogHalf = max(half, v.upperPad);
      a.jog = {m0, o.x - jogHalf, min(o.y, o.track) - half, o.x + jogHalf, max(o.y, o.track) + half};
      int c = column(o.x, o.side);
      a.wire = {m0, min(o.x, c) - wireHalf, o.track - half, max(o.x, c) + wireHalf, o.track + half};
      a.column = c;
      if (a.closed) {
        a.wire.x1 = min(a.wire.x1, c - rule::lowerPad[1]);
        a.wire.x2 = max(a.wire.x2, c + rule::lowerPad[1]);
        a.landing1 = {m0, c - rule::lowerPad[1], o.track - rule::lowerCross[1], c + rule::lowerPad[1], o.track + rule::lowerCross[1]};
        a.cut1 = {cutLayerName[1], c - cutHalfX[1], o.track - cutHalfY[1], c + cutHalfX[1], o.track + cutHalfY[1]};
        a.lead1 = {m1, c - half1, o.track - lead / 2, c + half1, o.track + lead / 2};
        // Two landings wider than the track wire leave a same-net notch
        // between them unless they touch or keep the spacing.
        int gap = abs(c - o.x) - (o.y != o.track ? jogHalf : v.upperPad) - rule::lowerPad[1];
        if ((o.y != o.track || v.upperCross > half) && rule::lowerCross[1] > half && gap > 0 &&
            gap < rule::parallelSpacing[0])
          continue;
        if (a.lead1.y1 < 0 || a.lead1.y2 * KS > (LI[1].vert ? DIEY : DIEX))
          continue;
      }
      if (int grow = rule::minLength[0] - (a.wire.x2 - a.wire.x1); (lone || a.closed) && grow > 0) {
        grow = GRID > 1 ? (grow + 2 * GRID - 1) / (2 * GRID) * GRID : (grow + 1) / 2;
        a.wire.x1 -= grow;
        a.wire.x2 += grow;
      }
      if (a.wire.x1 < 0 || a.wire.x2 * KS > (LI[0].vert ? DIEY : DIEX))
        continue;
    }
    if (!fits(a, net, state, nullptr))
      continue;
    ++routes[{o.kind, o.track, o.kind == 1 ? o.x : column(o.x, o.side), o.side}];
    result.push_back(a);
    if (result.size() == limit)
      break;
  }
  return result;
}
bool fits(const OffTrackAccess &a, int net, const Leads &state, const LayerShapes *avoid) {
  for (const auto *m : {&a.landing, &a.jog, &a.landing1})
    if ((m != &a.landing1 || a.closed) && (!state.metal0.clear(*m, net) || (avoid && !avoid->clear(*m, net))))
      return false;
  if (a.closed && !a.stacked && (!state.metal1.clear(a.lead1, net) || !state.cuts1.clear(a.cut1, net)))
    return false;
  if (a.stacked ? !state.metal1.clear(a.wire, net) || !state.cuts1.clear(a.cut1, net)
                : !state.metal0.clear(a.wire, net) || (avoid && !avoid->clear(a.wire, net)))
    return false;
  return state.cuts0.clear(a.cut, net) && (!a.protrudes || state.pins.clear(a.pad, net));
}
void placeLead(const OffTrackAccess &a, int net, Leads &state, bool add) {
  auto apply = [&](LayerShapes &layer, const Shape &s) { add ? layer.add(s, net) : layer.remove(s, net); };
  apply(state.metal0, a.landing);
  apply(state.metal0, a.jog);
  if (a.closed)
    apply(state.metal0, a.landing1);
  if (a.closed && !a.stacked)
    apply(state.metal1, a.lead1);
  apply(a.stacked ? state.metal1 : state.metal0, a.wire);
  apply(state.cuts0, a.cut);
  if (a.closed)
    apply(state.cuts1, a.cut1);
  if (a.protrudes)
    apply(state.pins, a.pad);
}
} // namespace brx::io
