// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/window_rules.hpp"
#include "brx/physical.hpp"

namespace brx {
namespace {
// check.py inserts a 570 nm GCell grid for these exports. TritonRoute uses
// seven cells per worker and the maximum spacing of the design's NDRs for its
// region query (4 um on Pad here). Both ends of a worker are inclusive.
int worker = 7 * 570, halo = 2000;
int upperEdge(int v) { return int(floor(double(v - halo) / worker + 0.5)) * worker + halo; }
int lowerEdge(int v) { return int(floor(double(v + halo) / worker + 0.5)) * worker - halo; }
using Track = pair<int, int>;
map<Track, vector<pair<int, Exposed>>> index;
int mergedOwner(int id) { return id < -2 ? -3 - id : id; }
} // namespace

void configureWindows(int pitchNm, int maxSpacingNm) {
  worker = 7 * pitchNm;
  halo = max(2000, maxSpacingNm);
}
int boundarySide(int track, int width, int gate) {
  if (gate <= width)
    return 0;
  int upper = upperEdge(track);
  int lower = lowerEdge(track);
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
  int edge = side < 0 ? upperEdge(x) : lowerEdge(x);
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
  for (auto v : t.cuts) {
    for (int l : {v.k - 1, v.k}) {
      if (l < 0)
        continue;
      int tr = cross(l, v) / KS, a = along(l, v) / KS;
      int half = l == v.k ? asap7::upperPadNm[v.k] : asap7::lowerPadNm[v.k];
      int other = l == v.k ? asap7::lowerPadNm[v.k] : asap7::upperPadNm[v.k];
      int side = boundarySide(tr, asap7::halfWidthNm[l], other);
      if (!side)
        continue;
      // The placeholder lower cut used for direct M2 terminals is never emitted.
      if (!v.k && any_of(t.pins.begin(), t.pins.end(),
                         [&](Cand c) { return c.via == 2 && c.x == v.x && c.y == v.y; }))
        continue;
      out.push_back({l, tr, a - half, a + half, side});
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
    for (auto q : nearby(view, p.layer, tr * KS, (p.low - c) * KS, (p.high + c) * KS))
      if (!isHalo(q.net))
        corners(errors, p, tr, q.lo / KS, q.hi / KS, mergedOwner(q.net));
  }
  // A candidate can face a pre-existing pad through the inward neighbor.
  for (auto run : t.runs) {
    int l = run.L, tr = run.t / KS;
    for (int d : {-1, 1}) {
      int pt = tr + d * asap7::pitchNm[l];
      if (!boundarySide(pt, asap7::halfWidthNm[l], 32))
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
    if (boundarySide(pt, asap7::halfWidthNm[l], 32) != -sign)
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
    if (hi - lo < asap7::minLengthNm[l])
      errors.insert({l, tr, (lo + hi) / 2, id});
    int c = asap7::cornerNm[l];
    for (int sign : {-1, 1}) {
      int nearTr = s.t + sign * asap7::pitchNm[l] * KS;
      for (int end : {lo, hi})
        for (auto v : nearby(view, l, nearTr, (end - c) * KS, (end + c) * KS)) {
          if (isHalo(v.net))
            continue; // coupling reservations have no polygon in the DEF
          if (asap7::facingEnds(lo * KS - v.hi, l))
            errors.insert({l, tr, lo, v.net});
          if (asap7::facingEnds(v.lo - hi * KS, l))
            errors.insert({l, tr, hi, v.net});
        }
    }
  }
  return errors;
}
bool windowClean(const Patch &patch, const View &v) {
  for (auto &[id, t] : patch)
    if (!windowErrors(id, t, v).empty())
      return false;
  return true;
}
} // namespace brx
