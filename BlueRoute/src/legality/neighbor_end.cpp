// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/polygon_fit.hpp"

namespace brx {
// A boundary-visible via can be immutable while the facing end on the
// inward track has free metal. Change only that end or its incident trunk.
bool moveFacingEnd(int id, Witness w) {
  int owner = w.neighbor;
  if (owner < 0 || owner >= int(layouts.size()))
    return false;
  static const Patch empty;
  auto &tree = layouts[owner];
  int radius = 2 * (rule::minLength[w.layer] + rule::gap[w.layer]) * KS;
  Via pos = crossing(0, w.layer, w.track * KS, w.along * KS);
  auto commit = [&](Tree trial) {
    Patch p{{owner, move(trial)}};
    if (!legalLocalEdit(owner, p, false))
      return false;
    View board{empty, p};
    const auto &focus = board.tree(id);
    if (windowErrors(id, focus, board).count(w) || physicalErrors(id, focus, board).count(w))
      return false;
    publish(p);
    return true;
  };
  for (int j = 0; j < int(tree.runs.size()); ++j) {
    auto s = tree.runs[j];
    if (abs(s.L - w.layer) > 1 || abs(s.t - cross(s.L, pos)) > radius || along(s.L, pos) < s.a - radius ||
        along(s.L, pos) > s.b + radius)
      continue;
    if (s.L == w.layer) {
      for (int d = 1; d * KS <= radius; ++d)
        for (int sign : {1, -1})
          for (bool low : {false, true}) {
            int edge = low ? s.a - LI[s.L].pad : s.b + LI[s.L].pad;
            if (abs(edge - w.along * KS) > radius)
              continue;
            Tree trial = tree;
            auto &changed = trial.runs[j];
            (low ? changed.a : changed.b) += d * sign * KS;
            if (changed.a <= changed.b && commit(move(trial)))
              return true;
          }
    }
    for (int steps = 1; steps <= 8; ++steps)
      for (int sign : {-1, 1}) {
        Tree trial = tree;
        if (translateTrunk(owner, trial, j, trackStep(s.L, s.t, sign * steps)) && commit(move(trial)))
          return true;
      }
  }
  return false;
}
// A witness against fixed metal that the net's own run would clear by
// growing along its track, where other nets' metal stops the growth. Edit
// the net whose end faces the run (an end shift, or a trunk translated a
// few tracks), and when that edit is itself blocked, the one net in its way
// too; then grow the run. All of it is one patch of at most three nets, and
// none of the moved nets may gain a witness.
bool clearFixedFacing(int id, Witness w) {
  if (w.neighbor >= 0 || isHalo(w.neighbor))
    return false;
  static const Patch empty;
  const View board{empty, empty};
  const auto &mine = layouts[id];
  const int radius = 2 * (rule::minLength[w.layer] + rule::gap[w.layer]) * KS;
  const Via pos = crossing(0, w.layer, w.track * KS, w.along * KS);
  vector<int> own;
  for (int i = 0; i < int(mine.runs.size()); ++i) {
    auto s = mine.runs[i];
    if (s.L == w.layer && s.t == w.track * KS && along(s.L, pos) >= s.a - radius && along(s.L, pos) <= s.b + radius)
      own.push_back(i);
  }
  if (own.empty())
    return false;
  auto errors = [](int net, const Tree &t, const View &v) {
    auto e = windowErrors(net, t, v);
    e.merge(physicalErrors(net, t, v));
    return e;
  };
  const auto mineBefore = errors(id, mine, board);
  map<int, set<Witness>> before;
  auto beforeOf = [&](int net) -> const set<Witness> & {
    auto it = before.find(net);
    if (it == before.end())
      it = before.emplace(net, errors(net, layouts[net], board)).first;
    return it->second;
  };
  // Clearance can change at a metal tip offset by a spacing, overlap, or pitch.
  auto displacements = [&](Seg s) {
    set<int> distances;
    auto add = [&](int d) {
      d = (abs(d) + KS - 1) / KS;
      if (d && d * KS <= radius)
        distances.insert(d);
    };
    int l = s.L, pad = LI[l].pad;
    vector<int> margins{0, rule::gap[l], rule::corner[l], rule::endToEnd[l],
                        rule::minLength[l], rule::keepoutSide[l], rule::pitch[l]};
    for (int m : margins) add(m * KS);
    for (int dt : {-1, 0, 1}) {
      int tr = trackStep(l, s.t, dt);
      if (!onTrack(l, tr))
        continue;
      for (int edge : {s.a - pad, s.b + pad})
        for (const auto &iv : nearby(board, l, tr, edge - radius, edge + radius))
          for (int tip : {iv.lo, iv.hi})
            for (int margin : margins) {
              add(tip - edge + margin * KS);
              add(tip - edge - margin * KS);
            }
    }
    return distances;
  };
  // grow the witness run inside the neighbours' edit p
  auto grow = [&](const Patch &p) {
    for (int i : own)
      for (int d : displacements(mine.runs[i])) {
        Patch q = p;
        q[id] = mine;
        auto &r = q[id].runs[i];
        bool high = abs(r.b - w.along * KS) <= abs(r.a - w.along * KS);
        (high ? r.b : r.a) += (high ? d : -d) * KS;
        if (!legalLocalEdit(id, q, false))
          continue;
        View view{empty, q};
        auto grown = errors(id, q.at(id), view);
        if (grown.count(w) || !includes(mineBefore.begin(), mineBefore.end(), grown.begin(), grown.end()))
          continue;
        bool kept = true;
        for (auto &[net, t] : q)
          if (net != id) {
            auto after = errors(net, t, view);
            const auto &b = beforeOf(net);
            kept = kept && includes(b.begin(), b.end(), after.begin(), after.end());
          }
        if (!kept)
          continue;
        publish(q);
        return true;
      }
    return false;
  };
  // the end shifts and trunk translations of net n's runs that pass `keep`
  auto edits = [&](int n, auto &&keep, auto &&visit) {
    const auto &tree = layouts[n];
    for (int j = 0; j < int(tree.runs.size()); ++j) {
      auto s = tree.runs[j];
      if (!keep(s))
        continue;
      for (int d : displacements(s))
        for (bool low : {false, true})
          for (int sign : {1, -1}) {
            Tree trial = tree;
            (low ? trial.runs[j].a : trial.runs[j].b) += d * sign * KS;
            if (trial.runs[j].a <= trial.runs[j].b && visit(move(trial)))
              return true;
          }
      for (int steps = 1; steps <= 4; ++steps)
        for (int sign : {-1, 1}) {
          Tree trial = tree;
          if (translateTrunk(n, trial, j, trackStep(s.L, s.t, sign * steps)) && visit(move(trial)))
            return true;
        }
    }
    return false;
  };
  auto movable = [&](const Iv &iv, int a, int b) {
    return iv.physical && iv.net >= 0 && iv.net != id && iv.net != a && iv.net != b &&
           iv.net < int(layouts.size()) && !hardNdr(iv.net) && !NETS[iv.net].opens;
  };
  set<int> owners;
  for (const auto &iv : nearby(board, w.layer, w.track * KS, w.along * KS - radius, w.along * KS + radius))
    if (movable(iv, -1, -1))
      owners.insert(iv.net);
  for (int owner : owners) {
    auto near = [&](Seg s) {
      return abs(s.L - w.layer) <= 1 && abs(s.t - cross(s.L, pos)) <= radius && along(s.L, pos) >= s.a - radius &&
             along(s.L, pos) <= s.b + radius;
    };
    if (edits(owner, near, [&](Tree trial) {
          Patch p{{owner, trial}};
          if (legalLocalEdit(owner, p, false))
            return grow(p);
          // the runs this edit changed, and the nets in their way
          const auto &old = layouts[owner];
          set<int> blockers;
          vector<Seg> changed;
          for (auto s : trial.runs)
            if (none_of(old.runs.begin(), old.runs.end(), [&](Seg o) { return key(o) == key(s); }))
              changed.push_back(s);
          for (auto s : changed)
            for (int dt : {-1, 0, 1})
              for (const auto &iv : nearby(board, s.L, trackStep(s.L, s.t, dt), s.a - 2 * LI[s.L].pad - LI[s.L].S,
                                           s.b + 2 * LI[s.L].pad + LI[s.L].S))
                if (movable(iv, owner, -1))
                  blockers.insert(iv.net);
          for (int x : blockers) {
            auto inWay = [&](Seg s) {
              return any_of(changed.begin(), changed.end(), [&](Seg c) {
                return s.L == c.L && abs(s.t - c.t) <= rule::pitch[s.L] * KS && s.a <= c.b + radius &&
                       s.b >= c.a - radius;
              });
            };
            if (edits(x, inWay, [&](Tree moved) {
                  Patch p2{{owner, trial}, {x, move(moved)}};
                  return legalLocalEdit(x, p2, false) && legalLocalEdit(owner, p2, false) && grow(p2);
                }))
              return true;
          }
          return false;
        }))
      return true;
  }
  return false;
}
} // namespace brx
