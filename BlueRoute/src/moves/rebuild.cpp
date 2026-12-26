// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/moves.hpp"
#include "brx/embedding.hpp"

namespace brx {
namespace {
// For two-pin nets enumerate the shared M2 track and M2/M3/M2 path
// families across the legal M1 access lists. Rank by metal plus via cost.
Tree twoPin(const Request &r, const Tree &old) {
  const auto &terms = NETS[r.id].terms;
  Tree best;
  long long limit = cost(old).score() + (r.hot ? 2 * rule::viaCost : 0);
  for (auto a : terms[0].refineAccess)
    for (auto b : terms[1].refineAccess) {
      if (a.via || b.via || same(a, b))
        continue;
      long long lower = (abs(a.x - b.x) + abs(a.y - b.y)) / KS;
      if (lower + 2 * rule::viaCost > limit)
        continue;
      auto tryTrack = [&](int track) {
        Tree t;
        t.pins = {a, b};
        t.cuts = {{0, a.x, a.y}, {0, b.x, b.y}};
        if (a.x == b.x) {
          t.runs = {{0, a.x, min(a.y, b.y), max(a.y, b.y)}};
        } else {
          t.runs = {{0, a.x, min(a.y, track), max(a.y, track)},
                    {1, track, min(a.x, b.x), max(a.x, b.x)},
                    {0, b.x, min(b.y, track), max(b.y, track)}};
          t.cuts.push_back({1, a.x, track});
          t.cuts.push_back({1, b.x, track});
        }
        if (cost(t).score() > limit)
          return;
        // Check the snapshot here to avoid spending the only proposal on an
        // obstructed alternative. The scheduler checks the joint result again.
        Patch trial{{r.id, move(t)}};
        if (!legalize(r.view.base, trial))
          return;
        auto price = cost(trial.begin()->second).score();
        if (price < limit) {
          limit = price;
          best = move(trial.begin()->second);
        }
      };
      if (a.x == b.x) {
        tryTrack(0);
        continue;
      }
      if (lower + 320 > limit)
        continue;
      int offset = int((limit - lower - 320) * KS / 2);
      int lo = max(0, min(a.y, b.y) - offset), hi = min(DIEY, max(a.y, b.y) + offset);
      int left, right;
      if (!OCC[0].reach(a.x, a.y, LI[0].pad, r.id, min(lo, a.y), max(hi, a.y), left, right))
        continue;
      lo = max(lo, left);
      hi = min(hi, right);
      if (!OCC[0].reach(b.x, b.y, LI[0].pad, r.id, min(lo, b.y), max(hi, b.y), left, right))
        continue;
      lo = max(lo, left);
      hi = min(hi, right);
      for (int tr = trackCeil(1, lo); tr <= hi && onTrack(1, tr); tr = trackStep(1, tr, 1)) {
        if (OCC[1].isFree(tr, min(a.x, b.x) - LI[1].pad, max(a.x, b.x) + LI[1].pad, r.id))
          tryTrack(tr);
      }
    }
  return best;
}
// A two-pin layer-0 / layer-1 / layer-0 path whose layer-0 legs may jog
// the wrong way around what blocks them (where the layer takes jogs).
Tree jogTwoPin(const Request &r, const Tree &old, long long limit) {
  const auto &terms = NETS[r.id].terms;
  Tree best;
  if (!jogEnable || !rule::wrongWayJogs[0] || NL < 2)
    return best;
  struct Pair {
    long long d;
    ::Cand a, b;
  };
  vector<Pair> pairs;
  for (auto a : terms[0].refineAccess)
    for (auto b : terms[1].refineAccess)
      if (!a.via && !b.via && !same(a, b) && a.x != b.x)
        pairs.push_back({llabs(a.x - b.x) + llabs(a.y - b.y), a, b});
  stable_sort(pairs.begin(), pairs.end(), [](const Pair &p, const Pair &q) { return p.d < q.d; });
  if (pairs.size() > 4)
    pairs.resize(4);
  static const vector<int> plan{0, 1, 0};
  for (auto &[d, a, b] : pairs) {
    if (d / KS + 2 * rule::viaCost > limit)
      continue;
    Req q{};
    q.net = r.id;
    q.L0 = 0, q.t0 = a.x, q.a0 = a.y, q.sx = a.x, q.sy = a.y;
    q.kind = 0, q.Lt = 0, q.tt = b.x, q.at = b.y, q.sa = q.sb = 0, q.ex = b.x, q.ey = b.y;
    int M = 4 * LI[1].tp;
    q.wx0 = max(0, min(a.x, b.x) - M), q.wx1 = min(DIEX, max(a.x, b.x) + M);
    q.wy0 = max(0, min(a.y, b.y) - M), q.wy1 = min(DIEY, max(a.y, b.y) + M);
    q.W = LI[1].tp;
    Searcher S;
    static const vector<int> flat{0};
    bool direct = S.jogDirect(q, 0);
    if (!direct && !S.run(q, plan, 400))
      continue;
    Tree t;
    t.pins = {a, b};
    t.cuts = {{0, a.x, a.y}, {0, b.x, b.y}};
    S.emit(q, direct ? flat : plan, [&](Seg s) { t.runs.push_back(s); }, [&](Jog j) { t.jogs.push_back(j); },
           [&](int k, int x, int y) { t.cuts.push_back({k, x, y}); });
    if (t.jogs.empty() || cost(t).score() > limit)
      continue;
    Patch trial{{r.id, move(t)}};
    if (!legalize(r.view.base, trial))
      continue;
    auto price = cost(trial.begin()->second).score();
    if (price < limit) {
      limit = price;
      best = move(trial.begin()->second);
    }
  }
  return best;
}
} // namespace
Tree buildTree(const Request &r) {
  const auto &old = r.view.tree(r.id);
  const auto &terms = NETS[r.id].terms;
  if (terms.size() == 2 && terms[0].ioL < 0 && terms[1].ioL < 0) {
    auto direct = twoPin(r, old);
    long long limit = direct.runs.empty() ? cost(old).score() + (r.hot ? 2 * rule::viaCost : 0) : cost(direct).score();
    auto jogged = jogTwoPin(r, old, limit);
    if (!jogged.runs.empty())
      return jogged;
    if (!direct.runs.empty()) {
      markLegal();
      return direct;
    }
  }
  int root = r.pick % terms.size();
  Tree t;
  t.pins = old.pins;
  for (size_t j = 0; j < terms.size(); ++j)
    if (terms[j].ioL >= 0) {
      root = j;
      break;
    }
  int firstSink = 1;
  bool spine = terms.size() > 2 && (r.pick % 3) == 0 &&
               none_of(terms.begin(), terms.end(), [](const Term &p) { return p.ioL >= 0; });
  if (spine) {
    vector<int> xs, ys;
    for (auto a : t.pins) {
      xs.push_back(a.x);
      ys.push_back(a.y);
    }
    sort(xs.begin(), xs.end());
    sort(ys.begin(), ys.end());
    bool vertical = ys.back() - ys.front() > xs.back() - xs.front();
    const auto &axial = vertical ? ys : xs;
    const auto &lateral = vertical ? xs : ys;
    int median = lateral[(lateral.size() - 1) / 2];
    for (int k = 0; k < 3 && t.runs.empty(); ++k) {
      int l = (vertical ? 0 : 1) + 2 * ((r.pick / 3 + k) % 3);
      if (l >= NL)
        continue;
      int mid = trackFloor(l, median);
      for (int j = 0; j <= 24; ++j) {
        int tr = trackStep(l, mid, (j % 2 ? 1 : -1) * ((j + 1) / 2));
        if (onTrack(l, tr) && OCC[l].isFree(tr, axial.front() - LI[l].pad, axial.back() + LI[l].pad, r.id)) {
          t.runs.push_back({l, tr, axial.front(), axial.back()});
          break;
        }
      }
    }
    if (t.runs.empty())
      return {};
    firstSink = 0;
  } else if (terms[root].ioL >= 0) {
    auto &p = terms[root];
    t.runs.push_back({p.ioL, p.iot, p.ioa, p.ioa});
  } else {
    auto a = t.pins[root];
    t.cuts.push_back({0, a.x, a.y});
    t.runs.push_back({0, a.x, a.y, a.y});
  }
  vector<bool> done(terms.size());
  done[root] = !spine;
  // Attach the undone sink nearest to the tree, first by index on ties.
  // Runs only grow or merge, so each sink's distance needs only the runs an
  // attachment added or changed.
  auto distance = [&](int u, Seg s) {
    auto point = Via{0, t.pins[u].x, t.pins[u].y};
    int a = along(s.L, point);
    return abs(cross(s.L, point) - s.t) + max({0, s.a - a, a - s.b});
  };
  vector<int> nearest(terms.size(), INT_MAX);
  auto lower = [](const vector<Seg> &runs, const vector<Seg> &old, auto f) {
    for (auto s : runs)
      if (!binary_search(old.begin(), old.end(), s, [](Seg x, Seg y) { return key(x) < key(y); }))
        f(s);
  };
  if (firstSink < int(terms.size()))
    for (int u = 0; u < int(terms.size()); ++u)
      if (!done[u]) {
        if (terms[u].ioL >= 0)
          return {};
        for (auto s : t.runs)
          nearest[u] = min(nearest[u], distance(u, s));
      }
  vector<Seg> before;
  for (size_t k = firstSink; k < terms.size(); ++k) {
    int sink = -1, near = INT_MAX;
    for (int u = 0; u < int(terms.size()); ++u)
      if (!done[u] && nearest[u] < near) {
        near = nearest[u];
        sink = u;
      }
    before = t.runs;
    sort(before.begin(), before.end(), [](Seg x, Seg y) { return key(x) < key(y); });
    if (sink < 0 || !attachPin(t, r.id, sink, t.pins[sink]))
      return {};
    done[sink] = true;
    lower(t.runs, before, [&](Seg s) {
      for (int u = 0; u < int(terms.size()); ++u)
        if (!done[u])
          nearest[u] = min(nearest[u], distance(u, s));
    });
  }
  if (spine && !trim(t, r.id))
    return {};
  return t;
}
Patch rebuild(const Request &r) {
  auto t = buildTree(r);
  if (t.runs.empty())
    return {};
  return {{r.id, move(t)}};
}
} // namespace brx
