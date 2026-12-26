// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/moves.hpp"
#include "brx/embedding.hpp"

namespace brx {
namespace {
bool pinLands(Seg s, Via v) {
  return (s.L == v.k || s.L + 1 == v.k) && s.t == cross(s.L, v) && contains(s, along(s.L, v));
}
} // namespace
bool detachPin(Tree &t, int id, int u) {
  if (NETS[id].terms[u].ioL >= 0)
    return false;
  auto a = t.pins[u];
  Via last{0, a.x, a.y};
  int layer = 0;
  for (;;) {
    auto it = find_if(t.cuts.begin(), t.cuts.end(), [&](auto v) { return key(v) == key(last); });
    if (it == t.cuts.end())
      return false;
    t.cuts.erase(it);
    auto s = find_if(t.runs.begin(), t.runs.end(), [&](Seg q) { return q.L == layer && pinLands(q, last); });
    if (s == t.runs.end())
      return false;
    int contacts = 0;
    Via next{};
    for (auto v : t.cuts)
      if (pinLands(*s, v)) {
        ++contacts;
        next = v;
      }
    for (const auto &p : NETS[id].terms)
      if (p.ioL == s->L && p.iot == s->t && contains(*s, p.ioa))
        ++contacts;
    if (contacts != 1 || !next.k)
      return contacts > 0 && trim(t, id);
    layer = next.k == layer ? layer - 1 : layer + 1;
    last = next;
    t.runs.erase(s);
  }
}
bool attachPin(Tree &t, int id, int u, Cand a) {
  // Embed bounded layer sequences from the new access to each nearby
  // existing conductor. Search reads the snapshot, final legality sees the overlay.
  if (NETS[id].terms[u].ioL >= 0 || a.via != 0)
    return false;
  vector<std::pair<int, int>> order;
  for (int i = 0; i < int(t.runs.size()); ++i) {
    auto s = t.runs[i];
    Via p{0, a.x, a.y};
    int d = abs(cross(s.L, p) - s.t) + max({0, s.a - along(s.L, p), along(s.L, p) - s.b});
    order.emplace_back(d, i);
  }
  // Pairs are distinct, so the five nearest are the same as after a full sort.
  partial_sort(order.begin(), order.begin() + min<size_t>(order.size(), 5), order.end());
  Searcher search;
  long long best = LLONG_MAX;
  vector<Seg> runs;
  vector<Via> cuts;
  vector<Jog> jogs;
  for (size_t i = 0; i < min<size_t>(order.size(), 5); ++i) {
    auto [d, j] = order[i];
    auto s = t.runs[j];
    Req q{};
    q.net = id;
    q.L0 = 0;
    q.sx = q.t0 = a.x;
    q.sy = q.a0 = a.y;
    q.Lt = s.L;
    q.tt = s.t;
    q.sa = s.a;
    q.sb = s.b;
    q.kind = 1;
    int alongGoal = clamp(along(s.L, {0, a.x, a.y}), s.a, s.b);
    auto goal = crossing(0, s.L, s.t, alongGoal);
    q.ex = goal.x;
    q.ey = goal.y;
    q.W = 6 * LI[1].tp;
    q.wx0 = max(0, min(a.x, q.ex) - q.W);
    q.wx1 = min(DIEX, max(a.x, q.ex) + q.W);
    q.wy0 = max(0, min(a.y, q.ey) - q.W);
    q.wy1 = min(DIEY, max(a.y, q.ey) + q.W);
    // Direct landing on the same M2 track.
    if (!s.L && a.x == s.t && d < best &&
        OCC[0].isFree(s.t, min(a.y, s.a) - LI[0].pad, max(a.y, s.b) + LI[0].pad, id)) {
      best = d;
      runs = {{0, s.t, min(a.y, alongGoal), max(a.y, alongGoal)}};
      cuts.clear();
      jogs.clear();
    }
    // A wrong-way jog onto a nearby layer-0 run: no via.
    q.kind = 0;
    q.at = alongGoal;
    if (!s.L && a.x != s.t && search.jogDirect(q, 0)) {
      static const vector<int> flat{0};
      long long price = 0;
      vector<Seg> ss;
      vector<Via> vv;
      vector<Jog> jj;
      search.emit(q, flat, [&](Seg g) { ss.push_back(g); price += g.b - g.a; },
                  [&](Jog j) { jj.push_back(j); price += j.t2 - j.t1; },
                  [&](int kk, int x, int y) { vv.push_back({kk, x, y}); });
      if (price < best) {
        best = price;
        runs = move(ss);
        cuts = move(vv);
        jogs = move(jj);
      }
    }
    for (int kind : {0, 1}) {
      q.kind = kind;
      q.at = alongGoal;
      const auto &plans = layerPlans(0, kind, s.L, d);
      for (size_t k = 0; k < min<size_t>(plans.size(), 8); ++k) {
        auto &plan = plans[k];
        long long price = (plan.size() - 1 + kind) * rule::viaCost * KS;
        if (price + d >= best || !search.run(q, plan, 40))
          continue;
        vector<Seg> ss;
        vector<Via> vv;
        vector<Jog> jj;
        search.emit(q, plan, [&](Seg g) { ss.push_back(g); price += g.b - g.a; },
                    [&](Jog j) { jj.push_back(j); price += j.t2 - j.t1; },
                    [&](int kk, int x, int y) { vv.push_back({kk, x, y}); });
        if (price < best) {
          best = price;
          runs = move(ss);
          cuts = move(vv);
          jogs = move(jj);
        }
      }
    }
  }
  if (best == LLONG_MAX)
    return false;
  t.pins[u] = a;
  t.runs.insert(t.runs.end(), runs.begin(), runs.end());
  t.cuts.insert(t.cuts.end(), cuts.begin(), cuts.end());
  t.jogs.insert(t.jogs.end(), jogs.begin(), jogs.end());
  t.cuts.push_back({0, a.x, a.y});
  canonical(t);
  return true;
}
bool reroutePin(Tree &t, int id, int u, unsigned pick) {
  const auto &p = NETS[id].terms[u];
  if (p.ioL >= 0 || !detachPin(t, id, u))
    return false;
  Cand a = pick % 2 ? t.pins[u] : p.refineAccess[pick % p.refineAccess.size()];
  return attachPin(t, id, u, a);
}
} // namespace brx
