// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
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

bool pinViewSafe(int id, int term, Cand a) {
  if (a.via != 0)
    return true;
  int x = a.y / KS, y = a.x / KS;
  int side = boundarySide(x, 9, 14);
  if (!side)
    return true;
  int edge = edgeNear(x, false, side < 0 ? halo : -halo);
  vector<array<int, 4>> projected;
  for (auto p : pinGeometry[id]) {
    auto r = p.rect;
    if (p.terminal != term || r.layer || (side < 0 ? r.x1 > edge : r.x2 < edge))
      continue;
    if (r.x1 <= x - 9 && r.x2 >= x + 9 && r.y1 <= y - 11 && r.y2 >= y + 11)
      return true;
    projected.push_back({r.x1 - x, r.y1 - y, r.x2 - x, r.y2 - y});
  }
  sort(projected.begin(), projected.end());
  // Calibrated patterns use relative geometry, independent of the master,
  // instance, net, orientation or absolute die position.
  static const set<vector<array<int, 4>>> unsafe{
#include "brx/asap7/pin_patterns.inc"
  };
  return !unsafe.count(projected);
}

vector<Exposed> exposedLandings(int id, const Tree &t) {
  vector<Exposed> out;
  // Fixed macro-access cuts (leadCuts) are written with the net and DRT
  // selects them through the same compound via box as a routed cut.
  vector<Via> cuts = t.cuts;
  if (id >= 0 && id < int(NETS.size()))
    cuts.insert(cuts.end(), NETS[id].leadCuts.begin(), NETS[id].leadCuts.end());
  for (auto v : cuts) {
    for (int l : {v.k - 1, v.k}) {
      if (l < 0)
        continue;
      int tr = cross(l, v) / KS, a = along(l, v) / KS;
      int half = l == v.k ? asap7::upperPadNm[v.k] : asap7::lowerPadNm[v.k];
      int other = l == v.k ? asap7::lowerPadNm[v.k] : asap7::upperPadNm[v.k];
      // DRT selects the entire via when its opposite-layer pad meets a
      // worker. The flush M6 variant reaches 34 nm on just one side of
      // the M5 wire. Its lower M5 plate can then appear without that wire.
      bool asymmetricGate = l == 3 && v.k == 4 && v.form != ViaForm::standard;
      int side = boundarySide(tr, asap7::halfWidthNm[l], asymmetricGate ? 34 : other, LI[l].vert);
      if (asymmetricGate && side != (v.form == ViaForm::leftM6 ? 1 : -1))
        side = 0;
      if (!side)
        continue;
      int low = a - half, high = a + half;
      if (l == 4 && v.k == 4 && v.form != ViaForm::standard) {
        low = a - (v.form == ViaForm::leftM6 ? 12 : 34);
        high = a + (v.form == ViaForm::leftM6 ? 34 : 12);
      }
      out.push_back({l, tr, low, high, side});
    }
  }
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
  int c = asap7::cornerNm[s.layer];
  for (int end : {low, high})
    if (asap7::shortSideKeepout(s.layer, s.low, s.high, end))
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
        !asap7::separatedEnds(p.low - pads[i - 1].high, p.layer))
      errors.insert({p.layer, p.track, p.low, id});
    int tr = p.track + p.inward * asap7::pitchNm[p.layer];
    int c = asap7::cornerNm[p.layer];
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
      int pt = tr + d * asap7::pitchNm[l];
      if (!boundarySide(pt, asap7::halfWidthNm[l], 34, LI[l].vert))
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
    int pt = tr + sign * asap7::pitchNm[l];
    if (boundarySide(pt, asap7::halfWidthNm[l], 34, LI[l].vert) != -sign)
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
set<Witness> physicalErrors(int id, const Tree &t, const View &view) {
  set<Witness> errors;
  for (auto s : t.runs) {
    int l = s.L, pad = LI[l].pad, lo = (s.a - pad) / KS, hi = (s.b + pad) / KS, tr = s.t / KS;
    auto fitted = fitFixedEnds(l,s.t,lo*KS,hi*KS);
    if (fitted.first != lo*KS) errors.insert({l,tr,lo,-2});
    if (fitted.second != hi*KS) errors.insert({l,tr,hi,-2});
    if (hi - lo < asap7::minLengthNm[l])
      errors.insert({l, tr, (lo + hi) / 2, id});
    if (l == 0) {
      allNearby(view, l, s.t, lo * KS - LI[l].S + 1, hi * KS + LI[l].S - 1, [&](Iv q) {
        if (q.net == fixedOwner(id) && (q.hi < lo * KS || q.lo > hi * KS))
          errors.insert({l, tr, q.hi < lo * KS ? lo : hi, id});
        return true;
      });
    }
    int c = max(asap7::cornerNm[l], asap7::minimumOverlap(l) / KS);
    auto neighbor = [&](Iv v) {
      if (!v.physical || isHalo(v.net))
        return true;
      if (v.net >= 0 && v.hi - v.lo >= asap7::minimumOverlap(l) &&
          asap7::shortOverlap(l, lo * KS, hi * KS, v.lo, v.hi))
        errors.insert({l, tr, lo * KS > v.lo ? lo : hi, v.net});
      if (asap7::facingEnds(lo * KS - v.hi, l))
        errors.insert({l, tr, lo, v.net});
      if (asap7::facingEnds(v.lo - hi * KS, l))
        errors.insert({l, tr, hi, v.net});
      return true;
    };
    for (int sign : {-1, 1}) {
      int nearTr = s.t + sign * asap7::pitchNm[l] * KS;
      if (hi - lo <= 2 * c)
        allNearby(view, l, nearTr, (lo - c) * KS, (hi + c) * KS, neighbor);
      else {
        allNearby(view, l, nearTr, (lo - c) * KS, (lo + c) * KS, neighbor);
        allNearby(view, l, nearTr, (hi - c) * KS, (hi + c) * KS, neighbor);
      }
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
