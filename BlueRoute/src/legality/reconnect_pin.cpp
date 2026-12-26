// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/construction_policy.hpp"
#include "brx/interval_bridge.hpp"
#include "brx/physical.hpp"
#include "brx/polygon_fit.hpp"

namespace brx {
namespace {
bool contact(Seg s, Via v) {
  return (s.L == v.k || s.L + 1 == v.k) && s.t == cross(s.L, v) && contains(s, along(s.L, v));
}
// Follow just the terminal's unique path up to its first junction.
// Already fitted branches outside that path retain their exact endcaps.
bool detachLeaf(int id, int u, Tree &t) {
  auto a = t.pins[u];
  if (a.via != 0)
    return false;
  Via last{0, a.x, a.y};
  for (int layer = 0;;) {
    auto cut = find_if(t.cuts.begin(), t.cuts.end(), [&](Via c) { return key(c) == key(last); });
    if (cut == t.cuts.end())
      return false;
    t.cuts.erase(cut);
    auto s = find_if(t.runs.begin(), t.runs.end(), [&](Seg s) { return s.L == layer && contact(s, last); });
    if (s == t.runs.end())
      return true;
    int count = 0;
    Via next{};
    for (auto c : t.cuts)
      if (contact(*s, c)) {
        ++count;
        next = c;
      }
    for (int j = 0; j < int(t.pins.size()); ++j) {
      if (j == u)
        continue;
      auto &p = NETS[id].terms[j];
      if ((p.ioL == s->L && p.iot == s->t && contains(*s, p.ioa)) ||
          (p.ioL < 0 && t.pins[j].via == 2 && layer == 0 && t.pins[j].x == s->t && contains(*s, t.pins[j].y)))
        ++count;
    }
    if (count != 1 || !next.k)
      return true;
    t.runs.erase(s);
    layer = next.k == layer ? layer - 1 : layer + 1;
    last = next;
  }
}
} // namespace
bool reconnectPinAtEnd(int id, Witness w) {
  const auto &net = NETS[id];
  const auto &old = layouts[id];
  if (old.pins.size() < 2)
    return false;
  const auto pos = crossing(0, w.layer, w.track * KS, w.along * KS);
  const int radius = 12 * rule::pitch[w.layer] * KS;
  static const Patch empty;
  for (int u = 0; u < int(old.pins.size()); ++u) {
    const auto &term = net.terms[u];
    auto a = old.pins[u];
    if (term.ioL >= 0 || abs(a.x - pos.x) + abs(a.y - pos.y) > radius)
      continue;
    Patch base{{id, old}};
    auto &trimmed = base.at(id);
    if (!detachLeaf(id, u, trimmed))
      continue;
    Net cut = net;
    cut.segs = trimmed.runs;
    cut.vias = trimmed.cuts;
    cut.wjogs = trimmed.jogs;
    auto groups = terminalGroups(id, cut);
    int other = groups[u ? 0 : 1];
    bool isolated = groups[u] != other;
    for (int j = 0; j < int(groups.size()); ++j)
      if (j != u && groups[j] != other)
        isolated = false;
    if (!isolated)
      continue;
    vector<Anchor> targets;
    for (auto [s, g] : componentRuns(id, cut)) {
      if (g != other || abs(s.t - cross(s.L, pos)) > radius)
        continue;
      int axis = along(s.L, pos), lo = max(s.a, axis - radius), hi = min(s.b, axis + radius);
      if (lo > hi)
        continue;
      for (int at : {clamp(axis, lo, hi), lo, hi})
        targets.push_back({-1, s.L, s.t, at, {0, 0, -1}});
    }
    if (targets.empty())
      continue;
    View view{empty, base};
    auto passable = [&](Seg s) {
      if (abs(s.t - cross(s.L, pos)) > radius || s.a < along(s.L, pos) - radius ||
          s.b > along(s.L, pos) + radius)
        return false;
      for (auto r : trimmed.runs)
        if (r.L == s.L && r.t == s.t && r.b >= s.a && s.b >= r.a) {
          s.a = min(s.a, r.a);
          s.b = max(s.b, r.b);
        }
      return fitPolygon(id, s, view, false);
    };
    for (auto b : term.refineAccess) {
      auto accept = [&](JoiningPath &path) {
        Patch p = base;
        auto &t = p.at(id);
        t.pins[u] = b;
        if (!b.via)
          t.cuts.push_back({0, b.x, b.y});
        t.cuts.insert(t.cuts.end(), path.cuts.begin(), path.cuts.end());
        t.runs.insert(t.runs.end(), path.runs.begin(), path.runs.end());
        View after{empty, p};
        int top = NETS[id].routingTop;
        for (auto v : path.cuts)
          NETS[id].routingTop = max(NETS[id].routingTop, v.k);
        if (!legalLocalEdit(id, p, false) || physicalErrors(id, t, after).count(w) ||
            windowErrors(id, t, after).count(w)) {
          NETS[id].routingTop = top;
          return false;
        }
        publish(p);
        return true;
      };
      JoiningPath path;
      if (intervalBridge(id, MAXL, {{u, 0, b.x, b.y, b}}, targets, path, accept, SIZE_MAX, passable))
        return true;
    }
  }
  return false;
}
} // namespace brx
