// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/interval_bridge.hpp"
#include "brx/occupancy.hpp"

namespace {
struct Interval {
  int layer, track, low, high, arrival, parent, source;
  bool jog = false; // entered from the parent by a wrong-way jog at arrival
};
struct Wave {
  const vector<Anchor> &sites;
  vector<Interval> nodes;
  map<tuple<int, int, int>, int> index;
  size_t head = 0;
  int containing(int layer, int track, int a) const {
    auto it = index.upper_bound({layer, track, a});
    if (it == index.begin())
      return -1;
    const auto &s = nodes[(--it)->second];
    return s.layer == layer && s.track == track && a <= s.high ? it->second : -1;
  }
};
bool trace(const Wave (&waves)[2], int first, int second, JoiningPath &path) {
  JoiningPath candidate;
  candidate.from = waves[0].sites[waves[0].nodes[first].source];
  candidate.to = waves[1].sites[waves[1].nodes[second].source];
  for (int side = 0; side < 2; ++side) {
    const auto &nodes = waves[side].nodes;
    int i = side ? second : first;
    int end = side ? nodes[i].arrival : waves[1].nodes[second].arrival;
    while (i >= 0) {
      const auto &s = nodes[i];
      candidate.runs.push_back({s.layer, s.track, min(s.arrival, end), max(s.arrival, end)});
      if (s.parent >= 0 && s.jog) {
        int other = nodes[s.parent].track;
        candidate.jogs.push_back({s.layer, s.arrival, min(s.track, other), max(s.track, other)});
      } else if (s.parent >= 0) {
        int k = max(s.layer, nodes[s.parent].layer);
        int x = LI[s.layer].vert ? s.track : s.arrival, y = LI[s.layer].vert ? s.arrival : s.track;
        for (auto v : candidate.cuts)
          if (v.k == k && CUT[k].conflict1({v.x, v.y, 0}, x, y))
            return false;
        candidate.cuts.push_back({k, x, y});
      }
      end = s.jog ? s.arrival : s.track;
      i = s.parent;
    }
  }
  path = move(candidate);
  return true;
}
} // namespace

// Multi-source traversal of the stationary board. Every candidate position
// on the same maximal free interval has the same set of crossings. With a
// box (x0, y0, x1, y1) that passable already confines every run to, free
// intervals are read only within the box and the die.
bool intervalBridge(int id, int top, const vector<Anchor> &from, const vector<Anchor> &to, JoiningPath &path,
                    const std::function<bool(JoiningPath &)> &accept, size_t quota,
                    const std::function<bool(Seg)> &passable, bool jogs, const array<int, 4> *box) {
  Wave waves[2] = {{from}, {to}};
  bool joined = false;
  auto enter = [&](int side, int l, int t, int a, int parent, int source, bool jog = false) {
    auto &wave = waves[side];
    if (l > top || !onTrack(l, t) || wave.containing(l, t, a) >= 0)
      return;
    int low, high, wlo = 0, whi = LI[l].vert ? DIEY : DIEX;
    if (box) {
      // the box within the die; a site outside the box does not enter
      int blo = LI[l].vert ? (*box)[1] : (*box)[0], bhi = LI[l].vert ? (*box)[3] : (*box)[2];
      int cross = LI[l].vert ? 0 : 1;
      if (t < (*box)[cross] || t > (*box)[cross + 2] || a < blo || a > bhi)
        return;
      wlo = max(wlo, blo), whi = min(whi, bhi);
    }
    if (!OCC[l].reach(t, a, LI[l].pad, id, wlo, whi, low, high))
      return;
    int index = wave.nodes.size();
    wave.index.emplace(make_tuple(l, t, low), index);
    wave.nodes.push_back({l, t, low, high, a, parent, source, jog});
    int meet = waves[1 - side].containing(l, t, a);
    if (meet >= 0)
      joined = trace(waves, side ? meet : index, side ? index : meet, path) &&
               (!accept || (bridgeSteps += 256, accept(path)));
  };
  for (int side = 0; side < 2; ++side)
    for (int i = 0; i < int(waves[side].sites.size()) && !joined; ++i) {
      auto &s = waves[side].sites[i];
      enter(side, s.layer, s.track, s.along, -1, i);
    }
  size_t crossings = 0;
  while (!joined && waves[0].head < waves[0].nodes.size() && waves[1].head < waves[1].nodes.size()) {
    int side = waves[0].nodes.size() - waves[0].head <= waves[1].nodes.size() - waves[1].head ? 0 : 1;
    auto &wave = waves[side];
    int i = wave.head++;
    auto s = wave.nodes[i];
    // The cut that entered this interval (bridgeEntryCuts).
    int entryK = -1, entryX = 0, entryY = 0;
    if (bridgeEntryCuts && s.parent >= 0 && !s.jog) {
      entryK = max(s.layer, wave.nodes[s.parent].layer);
      entryX = LI[s.layer].vert ? s.track : s.arrival;
      entryY = LI[s.layer].vert ? s.arrival : s.track;
    }
    for (int l : {s.layer + 1, s.layer - 1}) {
      if (l < 0 || l > top)
        continue;
      for (int t = trackCeil(l, s.low); !joined && onTrack(l, t) && t <= s.high; t = trackStep(l, t, 1)) {
        if (crossings++ == quota || ++bridgeSteps > bridgeCap)
          return false;
        if (wave.containing(l, t, s.track) >= 0)
          continue;
        int x = LI[s.layer].vert ? s.track : t, y = LI[s.layer].vert ? t : s.track;
        if (passable && !passable({s.layer, s.track, min(s.arrival, t), max(s.arrival, t)}))
          continue;
        if (entryK == max(l, s.layer) && CUT[entryK].conflict1({entryX, entryY, 0}, x, y))
          continue;
        if (CUT[max(l, s.layer)].check(x, y, id) >= 0)
          enter(side, l, t, s.track, i, s.source);
      }
    }
    // A wrong-way jog to a neighbouring track where the layer takes them:
    // at each crossing of the interval and at its ends.
    if (!jogs || joined || !rule::wrongWayJogs[s.layer])
      continue;
    const int L = s.layer, P = LI[L].pad, g = GRID * KS,
              extra = max(0, rule::jogGap[L] * KS - LI[L].S);
    int low = (s.low + g - 1) / g * g, high = s.high / g * g;
    vector<int> along{low, high};
    for (int l : {L + 1, L - 1})
      if (l >= 0 && l <= top)
        for (int t = trackCeil(l, low); onTrack(l, t) && t <= high; t = trackStep(l, t, 1))
          along.push_back(t);
    sort(along.begin(), along.end());
    along.erase(unique(along.begin(), along.end()), along.end());
    for (int d : {-1, 1}) {
      int nt = trackStep(L, s.track, d);
      if (!onTrack(L, nt))
        continue;
      for (int a : along) {
        if (joined || a < low || a > high || wave.containing(L, nt, a) >= 0)
          continue;
        if (crossings++ == quota || ++bridgeSteps > bridgeCap)
          return false;
        if (extra && (!OCC[L].isFree(s.track, a - P - extra, a + P + extra, id) ||
                      !OCC[L].isFree(nt, a - P - extra, a + P + extra, id)))
          continue;
        if (passable && !passable({L, s.track, min(s.arrival, a), max(s.arrival, a)}))
          continue;
        enter(side, L, nt, a, i, s.source, true);
      }
    }
  }
  return joined;
}
bool joinOpenedEscape(int id, const Anchor &opened, const vector<Anchor> &to, JoiningPath &path,
                      const std::function<bool(JoiningPath &)> &accept, const std::function<bool(Seg)> &passable,
                      bool jogs) {
  size_t quota = max<size_t>(8192, NETS[id].terms.size() * 256);
  return intervalBridge(id, MAXL, {opened}, to, path, accept, quota, passable, jogs);
}
