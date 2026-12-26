// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/construction_policy.hpp"
#include "brx/interval_bridge.hpp"
#include "brx/physical.hpp"
#include "brx/polygon_fit.hpp"

namespace brx {
namespace {
// The cut at an offending end can connect two arbitrary subtrees. Replace
// that contact locally without reconstructing either subtree or its pins.
using AcceptTree = function<bool(const Tree &, const View &)>;
bool bridgeCut(int id, int layer, Via center, Tree trimmed, const AcceptTree &improves) {
  static const Patch empty;
  Net net = NETS[id];
  net.segs = trimmed.runs;
  net.vias = trimmed.cuts;
  net.wjogs = trimmed.jogs;
  auto groups = terminalGroups(id, net);
  set<int> roots(groups.begin(), groups.end());
  if (roots.size() == 1) {
    // The terminals stay joined without the cut; metal that hung only on
    // it goes with it.
    dropFloating(id, trimmed);
    Patch patch{{id, trimmed}};
    View after{empty, patch};
    if (!legalLocalEdit(id, patch, false) || !improves(patch.at(id), after))
      return false;
    publish(patch);
    return true;
  }
  if (roots.size() != 2)
    return false;
  const int radius = 8 * KS * rule::pitch[layer];
  vector<Anchor> sites[2];
  for (auto [s, group] : componentRuns(id, net)) {
    if (!roots.count(group) || abs(s.t - cross(s.L, center)) > radius)
      continue;
    int axis = along(s.L, center);
    int a = max(s.a, axis - radius), b = min(s.b, axis + radius);
    if (a > b)
      continue;
    auto &side = sites[group != *roots.begin()];
    for (int at : {clamp(axis, a, b), a, b})
      side.push_back({-1, s.L, s.t, at, {0, 0, -1}});
  }
  if (sites[0].empty() || sites[1].empty())
    return false;
  Patch base{{id, trimmed}};
  View board{empty, base};
  auto passable = [&](Seg s) {
    return abs(s.t - cross(s.L, center)) <= radius && s.a >= along(s.L, center) - radius &&
           s.b <= along(s.L, center) + radius && fitPolygon(id, s, board, false);
  };
  auto accept = [&](JoiningPath &path) {
    if (!all_of(path.runs.begin(), path.runs.end(), passable))
      return false;
    Patch patch = base;
    auto &t = patch.at(id);
    t.runs.insert(t.runs.end(), path.runs.begin(), path.runs.end());
    t.cuts.insert(t.cuts.end(), path.cuts.begin(), path.cuts.end());
    dropFloating(id, t);
    const int previous = NETS[id].routingTop;
    for (auto v : path.cuts)
      NETS[id].routingTop = max(NETS[id].routingTop, v.k);
    View after{empty, patch};
    if (!legalLocalEdit(id, patch, false) || !improves(t, after)) {
      NETS[id].routingTop = previous;
      return false;
    }
    publish(patch);
    return true;
  };
  JoiningPath path;
  const int cx = center.x, cy = center.y;
  const array<int, 4> box{cx - radius, cy - radius, cx + radius, cy + radius};
  return intervalBridge(id, MAXL, sites[0], sites[1], path, accept, SIZE_MAX, passable, false, &box);
}
} // namespace
bool reconnectEnd(int id, Witness w) {
  const auto &old = layouts[id];
  for (int i = 0; i < int(old.runs.size()); ++i) {
    auto s = old.runs[i];
    if (s.L != w.layer || s.t != w.track * KS ||
        min(abs(s.a - LI[s.L].pad - w.along * KS), abs(s.b + LI[s.L].pad - w.along * KS)) > KS)
      continue;
    const auto center = crossing(0, w.layer, w.track * KS, w.along * KS);
    auto improves = [&](const Tree &t, const View &board) {
      return !physicalErrors(id, t, board).count(w) && !windowErrors(id, t, board).count(w);
    };
    auto incident = [&](Via c) {
      return c.k && (c.k == s.L || c.k == s.L + 1) && cross(s.L, c) == s.t && contains(s, along(s.L, c));
    };
    for (int j = 0; j < int(old.cuts.size()); ++j) {
      auto c = old.cuts[j];
      if (!incident(c) || abs(along(s.L, c) - w.along * KS) > 2 * LI[s.L].S)
        continue;
      Tree trimmed = old;
      trimmed.cuts.erase(trimmed.cuts.begin() + j);
      if (!trimContacts(id, trimmed, i))
        trimmed.runs.erase(trimmed.runs.begin() + i);
      if (bridgeCut(id, w.layer, center, move(trimmed), improves))
        return true;
    }
    // A two-contact wire may be trapped at both ends. Its incident
    // trunks can reconnect on an adjacent layer without this conductor.
    Tree trimmed = old;
    trimmed.cuts.erase(remove_if(trimmed.cuts.begin(), trimmed.cuts.end(), incident), trimmed.cuts.end());
    trimmed.runs.erase(trimmed.runs.begin() + i);
    if (bridgeCut(id, w.layer, center, move(trimmed), improves))
      return true;
  }
  return false;
}
// Reconnect an M5-to-M6 contact through reachable tracks on either
// subtree. Do not accept an exchange that just relocates its V5 violation.
bool reconnectV5(int id, Via contact, size_t previous) {
  Tree trimmed = layouts[id];
  auto hit = find_if(trimmed.cuts.begin(), trimmed.cuts.end(), [&](Via v) { return key(v) == key(contact); });
  if (hit == trimmed.cuts.end())
    return false;
  trimmed.cuts.erase(hit);
  auto improves = [&](const Tree &t, const View &) { return blockedLandings(id, t).size() < previous; };
  return bridgeCut(id, 4, contact, move(trimmed), improves);
}
} // namespace brx
