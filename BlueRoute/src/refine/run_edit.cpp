// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/moves.hpp"
#include "brx/window_rules.hpp"

namespace brx {
namespace {
bool lands(Seg s, Via c) {
  return (c.k == s.L || c.k == s.L + 1) && cross(s.L, c) == s.t && contains(s, along(s.L, c));
}
bool port(Seg s, const Term &p) { return p.ioL == s.L && p.iot == s.t && contains(s, p.ioa); }
int other(int l, Via c) { return c.k == l ? l - 1 : l + 1; }

// Move the cuts with the trunk, extend each perpendicular to its new
// intersection, then trim to the union of all surviving contact points.
bool relocate(Tree &t, int id, int index, int l, int track, bool local = false) {
  const Seg old = t.runs.at(index);
  if (!onTrack(l, track) || LI[l].vert != LI[old.L].vert)
    return false;
  for (const auto &p : NETS[id].terms)
    if (port(old, p))
      return false;
  vector<std::pair<int, int>> incident;
  for (int i = 0; i < int(t.cuts.size()); ++i) {
    Via c = t.cuts[i];
    if (!lands(old, c))
      continue;
    int adj = other(old.L, c);
    if (adj < 0 || abs(adj - l) != 1)
      return false;
    auto it = find_if(t.runs.begin(), t.runs.end(), [&](Seg s) { return s.L == adj && lands(s, c); });
    if (it == t.runs.end())
      return false;
    incident.emplace_back(i, it - t.runs.begin());
  }
  if (incident.size() < 2)
    return false;
  for (auto [via, j] : incident) {
    auto &q = t.runs[j];
    auto &c = t.cuts[via];
    q.a = min(q.a, track);
    q.b = max(q.b, track);
    c = crossing(max(l, q.L), l, track, along(old.L, c));
  }
  t.runs[index].t = track;
  t.runs[index].L = l;
  if (!local)
    return trim(t, id);
  for (auto [via, j] : incident)
    if (!trimContacts(id, t, j))
      return false;
  return trimContacts(id, t, index);
}
} // namespace
bool trim(Tree &t, int id) {
  // Only IO terminals (ioL >= 0) can be ports of a run: find them once.
  const auto &terms = NETS[id].terms;
  const Term *io[4];
  int ios = 0;
  bool many = false;
  for (const auto &p : terms)
    if (p.ioL >= 0) {
      if (ios < 4)
        io[ios++] = &p;
      else
        many = true;
    }
  for (auto &s : t.runs) {
    int lo = INT_MAX, hi = INT_MIN;
    auto touch = [&](int a) {
      lo = min(lo, a);
      hi = max(hi, a);
    };
    for (auto c : t.cuts)
      if (lands(s, c))
        touch(along(s.L, c));
    if (many) {
      for (const auto &p : terms)
        if (port(s, p))
          touch(p.ioa);
    } else
      for (int i = 0; i < ios; ++i)
        if (port(s, *io[i]))
          touch(io[i]->ioa);
    for (auto j : t.jogs)
      if (j.L == s.L && (j.t1 == s.t || j.t2 == s.t) && contains(s, j.a))
        touch(j.a);
    if (hi < lo)
      return false;
    s.a = lo;
    s.b = hi;
  }
  return true;
}
bool changeBranchLayer(Tree &t, int id, int i, int layer, int track) {
  return relocate(t, id, i, layer, track, true);
}
bool shiftRun(Tree &t, int id, int i, int target) {
  return t.runs.at(i).t != target && relocate(t, id, i, t.runs[i].L, target);
}
bool changeLayer(Tree &t, int id, int i, int layer) {
  if (layer < 0 || layer >= NL || abs(t.runs[i].L - layer) != 2)
    return false;
  int old = t.runs[i].t, a = trackFloor(layer, old), b = trackCeil(layer, old);
  return relocate(t, id, i, layer, old - a <= b - old ? a : b);
}
int preferredTrack(const Tree &t, int id, int index) {
  auto s = t.runs[index];
  vector<int> ends;
  for (auto c : t.cuts)
    if (lands(s, c)) {
      if (!c.k)
        return s.t;
      int adj = other(s.L, c);
      for (auto q : t.runs)
        if (q.L == adj && lands(q, c)) {
          int lo = INT_MAX, hi = INT_MIN;
          auto touch = [&](int a) {
            lo = min(lo, a);
            hi = max(hi, a);
          };
          for (auto d : t.cuts)
            if (key(d) != key(c) && lands(q, d))
              touch(along(adj, d));
          for (const auto &p : NETS[id].terms)
            if (port(q, p))
              touch(p.ioa);
          if (hi >= lo) {
            ends.push_back(lo);
            ends.push_back(hi);
          }
        }
    }
  if (ends.empty())
    return s.t;
  sort(ends.begin(), ends.end());
  int goal = clamp(s.t, ends[ends.size() / 2 - 1], ends[ends.size() / 2]);
  int a = trackFloor(s.L, goal), b = trackCeil(s.L, goal);
  return goal - a <= b - goal ? a : b;
}
} // namespace brx
