// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/polygon_fit.hpp"
#include "brx/end_bounds.hpp"
#include "brx/window_rules.hpp"

namespace brx {
namespace {
struct WireEnds {
  int owner, index, track, low, high;
  bool physical;
};
struct EndWindow {
  vector<WireEnds> wires;
  vector<EndBound> bounds;
  vector<EndGap> rules;
  int l, a, radius;
  void add(Iv iv, int track) {
    int lo = iv.lo / KS, hi = iv.hi / KS, idx = -1;
    EndBound left{lo, lo, lo}, right{hi, hi, hi};
    if (iv.net >= 0) {
      const auto &t = layouts[iv.net];
      auto it = find_if(t.runs.begin(), t.runs.end(), [&](Seg s) {
        return s.L == l && s.t == track * KS && s.a - LI[l].pad == iv.lo && s.b + LI[l].pad == iv.hi;
      });
      if (it != t.runs.end()) {
        idx = it - t.runs.begin();
        if (abs(lo - a) < radius)
          left = {max(0, lo - radius), lo + radius, lo};
        if (abs(hi - a) < radius)
          right = {hi - radius, min((LI[l].vert ? DIEY : DIEX) / KS, hi + radius), hi};
        for (auto c : t.cuts) {
          if ((c.k != l && c.k != l + 1) || cross(l, c) != it->t || !contains(*it, along(l, c)))
            continue;
          int center = along(l, c) / KS;
          int pad = c.k == l ? rule::upperPad[c.k] : rule::lowerPad[c.k];
          left.high = min(left.high, center - pad);
          right.low = max(right.low, center + pad);
        }
        int base = bounds.size();
        rules.push_back({base, base + 1, (requiredLength(l, it->t, lo * KS, hi * KS, t.cuts) + KS - 1) / KS});
      }
    }
    wires.push_back({iv.net, idx, track, lo, hi, iv.physical});
    bounds.push_back(left);
    bounds.push_back(right);
  }
  // Preserve the separation/overlap ordering everywhere except the
  // offending pair. For that pair try both legal alternatives.
  void relations(int i, int j, optional<bool> forceSeparation) {
    auto u = wires[i], v = wires[j];
    if (u.low > v.low) {
      swap(u, v);
      swap(i, j);
    }
    if (u.index < 0 && v.index < 0)
      return;
    if (u.track == v.track) {
      if (u.owner != v.owner && u.high <= v.low)
        rules.push_back({2 * i + 1, 2 * j, rule::gap[l]});
      return;
    }
    if (abs(u.track - v.track) != rule::pitch[l] || !u.physical || !v.physical)
      return;
    if (forceSeparation.value_or(u.high <= v.low)) {
      rules.push_back({2 * i + 1, 2 * j, rule::corner[l]});
    } else {
      int overlap = rule::minimumOverlap(l) / KS;
      if (u.owner < 0 || v.owner < 0 || u.high - u.low < overlap || v.high - v.low < overlap)
        overlap = 1;
      rules.push_back({2 * j, 2 * i + 1, overlap});
      rules.push_back({2 * i, 2 * j + 1, overlap});
    }
  }
};
} // namespace
bool packEndWindow(int id, Witness w) {
  int l = w.layer, pitch = rule::pitch[l];
  if (!rule::minimumOverlap(l) || w.neighbor == id)
    return false;
  static const Patch empty;
  View before{empty, empty};
  EndWindow win{{}, {}, {}, l, w.along, 3 * pitch};
  for (int d = -3; d <= 3; ++d) {
    int track = w.track + d * pitch;
    for (auto iv :
         nearby(before, l, track * KS, (w.along - 3 * win.radius) * KS, (w.along + 3 * win.radius) * KS))
      if (!isHalo(iv.net))
        win.add(iv, track);
  }
  int source = -1, neighbor = -1;
  for (int i = 0; i < int(win.wires.size()); ++i) {
    auto u = win.wires[i];
    if (u.owner == id && u.track == w.track && (u.low == w.along || u.high == w.along))
      source = i;
    if (u.owner == w.neighbor && abs(u.track - w.track) == pitch &&
        min(abs(u.high - w.along), abs(u.low - w.along)) < rule::minimumOverlap(l) / KS)
      neighbor = i;
  }
  if (source < 0 || neighbor < 0)
    return false;
  for (int i = 0; i < int(win.wires.size()); ++i)
    for (int j = 0; j < i; ++j)
      if (!(max(source, neighbor) == i && min(source, neighbor) == j))
        win.relations(i, j, nullopt);
  size_t base = win.rules.size();
  for (bool separate : {false, true}) {
    win.rules.resize(base);
    win.relations(source, neighbor, separate);
    vector<int> solution;
    if (!solveEnds(win.bounds, win.rules, win.radius, solution))
      continue;
    int lo = 0, hi = win.radius;
    while (lo < hi) {
      int mid = (lo + hi) / 2;
      if (solveEnds(win.bounds, win.rules, mid, solution))
        hi = mid;
      else
        lo = mid + 1;
    }
    // Pin unchanged endpoints first, then pin each remaining coordinate
    // as near to the original as the joint minimum displacement permits.
    auto bounds = win.bounds;
    for (size_t k = 0; k < bounds.size(); ++k) {
      auto b = bounds[k];
      int near = 0, far = lo;
      while (near < far) {
        int d = (near + far) / 2;
        bounds[k] = {max(b.low, b.original - d), min(b.high, b.original + d), b.original};
        if (solveEnds(bounds, win.rules, lo, solution))
          far = d;
        else
          near = d + 1;
      }
      bounds[k] = {max(b.low, b.original - near), min(b.high, b.original + near), b.original};
    }
    if (!solveEnds(bounds, win.rules, lo, solution))
      continue;
    Patch patch;
    for (int i = 0; i < int(win.wires.size()); ++i) {
      const auto &u = win.wires[i];
      if (u.index < 0 || (solution[2 * i] == u.low && solution[2 * i + 1] == u.high))
        continue;
      auto entry = patch.try_emplace(u.owner, layouts[u.owner]).first;
      auto &run = entry->second.runs[u.index];
      run.a = solution[2 * i] * KS + LI[l].pad;
      run.b = solution[2 * i + 1] * KS - LI[l].pad;
    }
    bool ok = !patch.empty();
    for (const auto &[net, t] : patch)
      if (!legalLocalEdit(net, patch, false)) {
        ok = false;
        break;
      }
    View after{empty, patch};
    for (const auto &[net, t] : patch)
      for (auto rule : {physicalErrors, windowErrors}) {
        auto old = rule(net, layouts[net], before), next = rule(net, t, after);
        ok &= includes(old.begin(), old.end(), next.begin(), next.end());
      }
    if (ok && !physicalErrors(id, after.tree(id), after).count(w)) {
      publish(patch);
      return true;
    }
  }
  return false;
}
} // namespace brx
