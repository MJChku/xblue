// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/polygon_fit.hpp"
#include "brx/fixed_tips.hpp"
#include "brx/window_rules.hpp"
#include "brx/physical.hpp"
#include "brx/nearby.hpp"

namespace brx {
namespace {
// check.py inserts a 570 nm GCell grid for these exports. TritonRoute uses
// seven cells per worker and the maximum spacing of the design's NDRs for its
// region query (4 um on Pad here). Both ends of a worker are inclusive.
array<int, 2> worker{3990, 3990}, origin{};
int halo = 2000;
array<vector<array<unsigned char, 2>>, 2> edgeDistances;
int edgeNear(int coordinate, bool yAxis, int offset) {
  int base = origin[yAxis] + offset;
  return int(floor(double(coordinate - base) / worker[yAxis] + 0.5)) * worker[yAxis] + base;
}
using Track = pair<int, int>;
map<Track, vector<pair<int, Exposed>>> index;
int mergedOwner(int id) { return id < -2 ? -3 - id : id; }
} // namespace

void configureWindows(array<int, 2> pitches, array<int, 2> origins, int maxSpacingNm) {
  for (int i = 0; i < 2; ++i)
    worker[i] = 7 * (pitches[i] ? pitches[i] : 570);
  origin = origins;
  halo = max(2000, maxSpacingNm);
  for (int axis = 0; axis < 2; ++axis) {
    auto &cache = edgeDistances[axis];
    int limit = (axis ? DIEX : DIEY) / KS;
    cache.clear();
    if (limit > 4 * 1024 * 1024)
      continue;
    cache.resize(limit + 1);
    for (int nm = 0; nm <= limit; ++nm)
      cache[nm] = {static_cast<unsigned char>(clamp(nm - edgeNear(nm, axis, halo), 0, 255)),
                   static_cast<unsigned char>(clamp(edgeNear(nm, axis, -halo) - nm, 0, 255))};
  }
}
int boundarySide(int track, int width, int gate, bool yAxis) {
  if (gate <= width)
    return 0;
  if (width >= 0 && gate < 255 && unsigned(track) < edgeDistances[yAxis].size()) {
    auto distances = edgeDistances[yAxis][track];
    if (width < distances[0] && distances[0] <= gate)
      return -1;
    return width < distances[1] && distances[1] <= gate;
  }
  int upper = edgeNear(track, yAxis, halo);
  int lower = edgeNear(track, yAxis, -halo);
  if (track - upper > width && track - upper <= gate)
    return -1;
  if (lower - track > width && lower - track <= gate)
    return 1;
  return 0;
}

namespace {
// Within a worker that admits the via through its compound bounding box,
// only the pin shapes that reach into the worker accompany the via's lower
// pad. A pad that is then a separate polygon closer than the lower layer's
// minimum spacing to a visible piece of its own pin is reported.
bool partialPinConflict(const vector<array<int, 4>> &visible, array<int, 4> pad, long long spacing) {
  vector<array<int, 4>> rects{pad};
  rects.insert(rects.end(), visible.begin(), visible.end());
  vector<int> parent(rects.size());
  iota(parent.begin(), parent.end(), 0);
  auto root = [&](int i) {
    while (parent[i] != i)
      i = parent[i] = parent[parent[i]];
    return i;
  };
  for (size_t i = 0; i < rects.size(); ++i)
    for (size_t j = i + 1; j < rects.size(); ++j) {
      auto a = rects[i], b = rects[j];
      if (a[0] <= b[2] && b[0] <= a[2] && a[1] <= b[3] && b[1] <= a[3])
        parent[root(i)] = root(j);
    }
  for (size_t j = 1; j < rects.size(); ++j) {
    if (root(j) == root(0))
      continue;
    for (size_t i = 0; i < rects.size(); ++i) {
      if (root(i) != root(0))
        continue;
      auto a = rects[i], r = rects[j];
      long long dx = max({a[0] - r[2], r[0] - a[2], 0}), dy = max({a[1] - r[3], r[1] - a[3], 0});
      if (dx * dx + dy * dy < spacing * spacing)
        return true;
    }
  }
  return false;
}
} // namespace

bool pinViewSafe(int id, int term, Cand a) {
  if (a.via != 0)
    return true;
  int x = a.y / KS, y = a.x / KS;
  const int across = pinPadAcross(a.alt), along = pinPadAlong(a.alt);
  int side = boundarySide(x, across, rule::upperPad[0]);
  if (!side)
    return true;
  int edge = edgeNear(x, false, side < 0 ? halo : -halo);
  vector<array<int, 4>> projected;
  for (auto p : pinGeometry[id]) {
    auto r = p.rect;
    if (p.terminal != term || r.layer || (side < 0 ? r.x1 > edge : r.x2 < edge))
      continue;
    if (r.x1 <= x - across && r.x2 >= x + across && r.y1 <= y - along && r.y2 >= y + along)
      return true;
    projected.push_back({r.x1 - x, r.y1 - y, r.x2 - x, r.y2 - y});
  }
  sort(projected.begin(), projected.end());
  // Partial pin geometries for which DRT reports a V1 short on the via
  // tile, keyed by geometry relative to the cut (tools/
  // calibrate_pin_access.py against paired DRT probes; the ASAP7 RVT
  // library yields 218). Four of them have no separate piece of the pin
  // near the pad: a single visible rectangle that the pad overlaps.
  static const set<vector<array<int, 4>>> unsafe{
#include "brx/asap7/pin_patterns.inc"
  };
  return !unsafe.count(projected) && !partialPinConflict(projected, {-across, -along, across, along}, PIN.spacing);
}

vector<Exposed> exposedLandings(int id, const Tree &t) {
  vector<Exposed> out;
  // Fixed macro-access cuts (leadCuts) are written with the net and DRT
  // selects them through the same compound via box as a routed cut.
  auto inspect = [&](Via v) {
    for (int l : {v.k - 1, v.k}) {
      if (l < 0)
        continue;
      int tr = cross(l, v) / KS, a = along(l, v) / KS;
      int half = l == v.k ? rule::upperPad[v.k] : rule::lowerPad[v.k];
      int other = l == v.k ? rule::lowerPad[v.k] : rule::upperPad[v.k];
      // DRT selects the entire via when its opposite-layer pad meets a
      // worker. The flush upper variant reaches flushFar on just one side of
      // the lower wire. Its lower plate can then appear without that wire.
      bool asymmetricGate = l == FLUSH - 1 && v.k == FLUSH && v.form != ViaForm::standard;
      int side = boundarySide(tr, rule::halfWidth[l], asymmetricGate ? flushFar() : other, LI[l].vert);
      if (asymmetricGate && side != (v.form == ViaForm::leftM6 ? 1 : -1))
        side = 0;
      if (!side)
        continue;
      int low = a - half, high = a + half;
      if (l == FLUSH && v.k == FLUSH && v.form != ViaForm::standard) {
        low = a - (v.form == ViaForm::leftM6 ? flushNear() : flushFar());
        high = a + (v.form == ViaForm::leftM6 ? flushFar() : flushNear());
      }
      out.push_back({l, tr, low, high, side});
    }
  };
  for (auto v : t.cuts)
    inspect(v);
  if (id >= 0 && id < int(NETS.size()))
    for (auto v : NETS[id].leadCuts)
      inspect(v);
  sort(out.begin(), out.end(),
       [](auto a, auto b) { return tie(a.layer, a.track, a.low) < tie(b.layer, b.track, b.low); });
  size_t n = 0;
  for (auto s : out) {
    if (n && out[n - 1].layer == s.layer && out[n - 1].track == s.track && out[n - 1].high >= s.low)
      out[n - 1].high = max(out[n - 1].high, s.high);
    else
      out[n++] = s;
  }
  out.resize(n);
  return out;
}
void addExposed(int id, Exposed s) {
  index[{s.layer, s.track}].emplace_back(id, s);
}
void indexExposed(int id, const Tree &t, bool add) {
  for (auto s : exposedLandings(id, t)) {
    auto &v = index[{s.layer, s.track}];
    if (add)
      v.emplace_back(id, s);
    else
      v.erase(remove_if(v.begin(), v.end(), [&](auto &p) { return p.first == id; }), v.end());
  }
}

namespace {
void corners(set<Witness> &errors, Exposed s, int tr, int low, int high, int other) {
  int c = rule::corner[s.layer];
  for (int end : {low, high})
    if (rule::shortSideKeepout(s.layer, s.low, s.high, end))
      errors.insert({s.layer, s.track, clamp(end, s.low, s.high), other});
  if (low - s.high >= 0 && low - s.high < c)
    errors.insert({s.layer, s.track, s.high, other});
  if (s.low - high >= 0 && s.low - high < c)
    errors.insert({s.layer, s.track, s.low, other});
}
} // namespace

set<Witness> windowErrors(int id, const Tree &t, const View &view) {
  set<Witness> errors;
  auto pads = exposedLandings(id, t);
  for (size_t i = 0; i < pads.size(); ++i) {
    auto p = pads[i];
    if (i && pads[i - 1].layer == p.layer && pads[i - 1].track == p.track &&
        !rule::separatedEnds(p.low - pads[i - 1].high, p.layer))
      errors.insert({p.layer, p.track, p.low, id});
    int tr = p.track + p.inward * rule::pitch[p.layer];
    int c = rule::corner[p.layer];
    // DRT unites a net's pin shapes and its routed wires into one polygon,
    // so touching or overlapping intervals of one owner have corners only at
    // the ends of their union. Testing each interval alone reports a superset.
    vector<Iv> metal;
    for (auto q : nearby(view, p.layer, tr * KS, (p.low - c) * KS, (p.high + c) * KS))
      if (q.physical && !isHalo(q.net)) {
        q.net = mergedOwner(q.net);
        metal.push_back(q);
      }
    if (unitedCorners)
      sort(metal.begin(), metal.end(), [](Iv a, Iv b) { return tie(a.net, a.lo, a.hi) < tie(b.net, b.lo, b.hi); });
    for (size_t j = 0; j < metal.size();) {
      Iv u = metal[j++];
      while (unitedCorners && j < metal.size() && metal[j].net == u.net && metal[j].lo <= u.hi)
        u.hi = max(u.hi, metal[j++].hi);
      corners(errors, p, tr, u.lo / KS, u.hi / KS, u.net);
    }
  }
  // A candidate can face a pre-existing pad through the inward neighbor.
  for (auto run : t.runs) {
    int l = run.L, tr = run.t / KS;
    for (int d : {-1, 1}) {
      int pt = tr + d * rule::pitch[l];
      if (!boundarySide(pt, rule::halfWidth[l], viaReach, LI[l].vert))
        continue;
      auto check = [&](int owner, Exposed p) {
        if (p.layer == l && p.track == pt && p.inward == -d)
          corners(errors, p, tr, (run.a - LI[l].pad) / KS, (run.b + LI[l].pad) / KS, owner);
      };
      if (auto it = index.find({l, pt}); it != index.end())
        for (auto [owner, p] : it->second)
          if (owner != id && !view.shadowed(owner))
            check(owner, p);
      view.local([&](int owner, const Tree &tree) {
        if (owner != id)
          for (auto p : exposedLandings(owner, tree))
            check(owner, p);
      });
    }
  }
  return errors;
}
vector<Exposed> facingPads(int l, int track, int owner, const View &v) {
  vector<Exposed> out;
  int tr = track / KS;
  for (int sign : {-1, 1}) {
    int pt = tr + sign * rule::pitch[l];
    if (boundarySide(pt, rule::halfWidth[l], viaReach, LI[l].vert) != -sign)
      continue;
    if (auto it = index.find({l, pt}); it != index.end())
      for (auto [id, p] : it->second)
        if (!v.shadowed(id))
          out.push_back(p);
    v.local([&](int id, const Tree &tree) {
      for (auto p : exposedLandings(id, tree))
        if (p.layer == l && p.track == pt && p.inward == -sign)
          out.push_back(p);
    });
  }
  return out;
}
int wideRequiredLength(int L, int t, int lo, int hi, const vector<Via> &cuts) {
  const long long width = 2LL * rule::halfWidth[L];
  // Along extents (KS) of landings wider than the wire, with their widths.
  vector<array<int, 3>> wide;
  for (const Via &v : cuts) {
    if ((v.k != L && v.k != L + 1) || cross(L, v) != t)
      continue;
    int pad = v.k == L ? rule::upperPad[v.k] : rule::lowerPad[v.k];
    int span = v.k == L ? rule::upperCross[v.k] : rule::lowerCross[v.k];
    if (v.form == ViaForm::alternatePin && v.k == L) {
      pad = ALT.upperPad;
      span = ALT.upperCross;
    } else if (v.form != ViaForm::standard)
      continue;
    int a = max(lo, along(L, v) - pad * KS), b = min(hi, along(L, v) + pad * KS);
    if (2LL * span > width && a < b)
      wide.push_back({a, b, 2 * span});
  }
  long long extra = 0;
  if (!wide.empty()) {
    vector<int> edges;
    for (auto [a, b, w] : wide)
      edges.push_back(a), edges.push_back(b);
    sort(edges.begin(), edges.end());
    for (size_t i = 0; i + 1 < edges.size(); ++i) {
      int widest = 0;
      for (auto [a, b, w] : wide)
        if (a <= edges[i] && edges[i + 1] <= b)
          widest = max(widest, w);
      if (widest)
        extra += (widest - width) * (edges[i + 1] - edges[i]);
    }
  }
  return max<long long>(rule::minSize[L] * KS, rule::minLength[L] * KS - extra / width);
}
set<Witness> physicalErrors(int id, const Tree &t, const View &view) {
  set<Witness> errors;
  // A cut landing facing an off-track lead's tip (padFacesLeadTip).
  for (const auto &v : t.cuts)
    for (int l : {v.k - 1, v.k}) {
      if (l < 0 || l >= NL || !rule::corner[l])
        continue;
      int tr = cross(l, v), a = along(l, v), pad = (l == v.k ? rule::upperPad[v.k] : rule::lowerPad[v.k]) * KS;
      if (padFacesLeadTip(l, tr, a - pad, a + pad))
        errors.insert({l, tr / KS, a / KS, -2});
    }
  for (auto s : t.runs) {
    int l = s.L, pad = LI[l].pad, lo = (s.a - pad) / KS, hi = (s.b + pad) / KS, tr = s.t / KS;
    auto fitted = fitFixedEnds(l,s.t,lo*KS,hi*KS);
    if (fitted.first != lo*KS) errors.insert({l,tr,lo,-2});
    if (fitted.second != hi*KS) errors.insert({l,tr,hi,-2});
    long long jogged = t.jogs.empty() ? -1 : joggedLength(t.runs, t.jogs, s);
    if (jogged >= 0 ? jogged < requiredLength(l, s.t, 0, 0, {})
                    : (hi - lo) * KS < requiredLength(l, s.t, lo * KS, hi * KS, t.cuts))
      errors.insert({l, tr, (lo + hi) / 2, id});
    if (l == 0) {
      allNearby(view, l, s.t, lo * KS - LI[l].S + 1, hi * KS + LI[l].S - 1, [&](Iv q) {
        if (q.net == fixedOwner(id) && (q.hi < lo * KS || q.lo > hi * KS))
          errors.insert({l, tr, q.hi < lo * KS ? lo : hi, id});
        return true;
      });
    }
    int c = max(rule::corner[l], rule::minimumOverlap(l) / KS);
    auto neighbor = [&](Iv v) {
      if (!v.physical || isHalo(v.net))
        return true;
      if (v.net >= 0 && v.hi - v.lo >= rule::minimumOverlap(l) &&
          rule::shortOverlap(l, lo * KS, hi * KS, v.lo, v.hi))
        errors.insert({l, tr, lo * KS > v.lo ? lo : hi, v.net});
      if (rule::facingEnds(lo * KS - v.hi, l))
        errors.insert({l, tr, lo, v.net});
      if (rule::facingEnds(v.lo - hi * KS, l))
        errors.insert({l, tr, hi, v.net});
      return true;
    };
    auto besides = [&](int nearTr) {
      if (hi - lo <= 2 * c)
        allNearby(view, l, nearTr, (lo - c) * KS, (hi + c) * KS, neighbor);
      else {
        allNearby(view, l, nearTr, (lo - c) * KS, (lo + c) * KS, neighbor);
        allNearby(view, l, nearTr, (hi - c) * KS, (hi + c) * KS, neighbor);
      }
    };
    for (int sign : {-1, 1}) {
      int nearTr = s.t + sign * rule::pitch[l] * KS;
      besides(nearTr);
      // The grid's own neighbour track where it is not one LEF pitch away
      // (a 37 nm M2 grid), if its wires come closer than the corner spacing.
      // ASAP7's 45 nm FIRSTLASTPITCH step at the rails leaves 27 nm.
      int next = gridNeighbor(l, s.t, sign);
      if (next >= 0 && next != nearTr && abs(next - s.t) - 2 * rule::halfWidth[l] * KS < rule::corner[l] * KS)
        besides(next);
    }
  }
  return errors;
}
// Errors a routed tree adds beyond those of its fixed macro-access cuts.
// A lead cut cannot move; closure repairs its facing neighbor instead.
set<Witness> addedWindowErrors(int id, const Tree &t, const View &v) {
  auto errors = windowErrors(id, t, v);
  if (errors.empty() || id < 0 || id >= int(NETS.size()) || NETS[id].leadCuts.empty())
    return errors;
  for (auto w : windowErrors(id, Tree{}, v))
    errors.erase(w);
  return errors;
}
bool windowClean(const Patch &patch, const View &v) {
  for (auto &[id, t] : patch)
    if (!addedWindowErrors(id, t, v).empty())
      return false;
  return true;
}
} // namespace brx
