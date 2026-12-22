// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/window_rules.hpp"

namespace brx {
bool trimContacts(int id, Tree &t, int index) {
  auto &s = t.runs[index];
  int lo = INT_MAX, hi = INT_MIN;
  auto touch = [&](int a) {
    lo = min(lo, a);
    hi = max(hi, a);
  };
  for (auto c : t.cuts)
    if ((c.k == s.L || c.k == s.L + 1) && cross(s.L, c) == s.t && contains(s, along(s.L, c)))
      touch(along(s.L, c));
  for (const auto &term : NETS[id].terms)
    if (term.ioL == s.L && term.iot == s.t && contains(s, term.ioa))
      touch(term.ioa);
  if (lo > hi)
    return false;
  s.a = lo;
  s.b = hi;
  return true;
}

// Pull one endpoint via back into its own wire. Preserve the far perpendicular
// by reconnecting to it through two cuts and a short parallel bridge.
bool jogEnd(int id, Tree &t, int run, int cut, int newA, int hook, int hookTrack) {
  auto s = t.runs[run];
  auto old = t.cuts[cut];
  if (!old.k || (old.k != s.L && old.k != s.L + 1))
    return false;
  int adj = old.k == s.L ? s.L - 1 : s.L + 1;
  if (hook < 0 || hook >= NL || abs(hook - adj) != 1 || !onTrack(adj, newA) || !onTrack(hook, hookTrack) ||
      newA == along(s.L, old) || hookTrack == s.t)
    return false;
  int oldA = along(s.L, old);
  auto it = find_if(t.runs.begin(), t.runs.end(),
                    [&](Seg q) { return q.L == adj && q.t == oldA && contains(q, s.t); });
  if (it == t.runs.end())
    return false;
  int j = it - t.runs.begin();
  it->a = min(it->a, hookTrack);
  it->b = max(it->b, hookTrack);
  int hookCut = max(hook, adj);
  t.cuts[cut] = crossing(old.k, s.L, s.t, newA);
  t.cuts.push_back(crossing(hookCut, hook, hookTrack, oldA));
  t.cuts.push_back(crossing(hookCut, hook, hookTrack, newA));
  t.runs[run].a = min(s.a, newA);
  t.runs[run].b = max(s.b, newA);
  if (!trimContacts(id, t, run) || !trimContacts(id, t, j))
    return false;
  t.runs.push_back({adj, newA, min(hookTrack, s.t), max(hookTrack, s.t)});
  t.runs.push_back({hook, hookTrack, min(oldA, newA), max(oldA, newA)});
  return true;
}
// An exposed via pair can require changing distance along the original
// track. Reconnect the displaced cut through either side of its other layer.
bool jogWitness(int id, Witness w) {
  static const Patch empty;
  const auto &old = layouts[id];
  for (int i = 0; i < int(old.runs.size()); ++i) {
    auto s = old.runs[i];
    if (s.L != w.layer || s.t != w.track * KS || w.along * KS < s.a - LI[s.L].pad ||
        w.along * KS > s.b + LI[s.L].pad)
      continue;
    for (int k = 0; k < int(old.cuts.size()); ++k) {
      auto c = old.cuts[k];
      if (!c.k || (c.k != s.L && c.k != s.L + 1) || cross(s.L, c) != s.t || !contains(s, along(s.L, c)))
        continue;
      int adj = c.k == s.L ? s.L - 1 : s.L + 1;
      for (int hook : {2 * adj - s.L, s.L}) {
        if (hook < 0 || hook >= NL)
          continue;
        for (int d : {-1, 1, -2, 2, -3, 3, -4, 4})
          for (int h : {0, -1, 1, -2, 2, -3, 3, -4, 4, -5, 5, -6, 6, -7, 7, -8, 8}) {
            Patch p{{id, old}};
            auto &t = p.at(id);
            if (!jogEnd(id, t, i, k, trackStep(adj, along(s.L, c), d), hook,
                        trackStep(hook, trackFloor(hook, s.t), h)) ||
                !legalLocalEdit(id, p, false))
              continue;
            View view{empty, p};
            if (physicalErrors(id, t, view).count(w) || windowErrors(id, t, view).count(w))
              continue;
            publish(p);
            return true;
          }
      }
    }
  }
  return false;
}
} // namespace brx
