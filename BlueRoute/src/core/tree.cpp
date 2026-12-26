// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/nearby.hpp"

namespace brx {
vector<Seg> mergeRuns(vector<Seg> runs) {
  sort(runs.begin(), runs.end(), [](auto a, auto b) { return key(a) < key(b); });
  size_t count = 0;
  for (auto s : runs) {
    if (count) {
      auto &p = runs[count - 1];
      if (p.L == s.L && p.t == s.t && s.a - p.b < 2 * LI[s.L].pad + LI[s.L].S) {
        p.b = max(s.b, p.b);
        continue;
      }
    }
    runs[count++] = s;
  }
  runs.resize(count);
  return runs;
}
void canonical(Tree &t) {
  sort(t.cuts.begin(), t.cuts.end(), [](auto a, auto b) { return key(a) < key(b); });
  t.cuts.erase(unique(t.cuts.begin(), t.cuts.end(), [](auto a, auto b) { return key(a) == key(b); }),
               t.cuts.end());
  for (auto v : t.cuts)
    for (int l : {v.k - 1, v.k})
      if (l >= 0)
        t.runs.push_back({l, cross(l, v), along(l, v), along(l, v)});
  // A run of the net on a track a jog crosses, closer to the jog's pad than
  // the layer spacing, reaches the jog: no same-net notch.
  for (auto j : t.jogs)
    for (auto &s : t.runs)
      if (s.L == j.L && s.t >= j.t1 && s.t <= j.t2 && !runAt(s, j.L, s.t, j.a)) {
        int P = LI[j.L].pad, gap = max(s.a - P - (j.a + P), j.a - P - (s.b + P));
        if (gap < LI[j.L].S) {
          s.a = min(s.a, j.a);
          s.b = max(s.b, j.a);
        }
      }
  t.runs = mergeRuns(move(t.runs));
  // An edit that moved a jog's run away leaves the jog stray: drop it.
  t.jogs.erase(remove_if(t.jogs.begin(), t.jogs.end(),
                         [&](const Jog &j) {
                           auto at = [&](int tr) {
                             return any_of(t.runs.begin(), t.runs.end(), [&](Seg s) { return runAt(s, j.L, tr, j.a); });
                           };
                           return !at(j.t1) || !at(j.t2);
                         }),
               t.jogs.end());
}
Cost cost(const Tree &t) {
  Cost c{0, 0};
  for (auto v : t.cuts)
    c.vias += rule::viaWeight[v.k];
  for (auto s : t.runs)
    if (s.a != s.b) {
      int margin = LI[s.L].pad - LI[s.L].ext;
      c.wire += (s.b + margin) / KS - (s.a - margin) / KS;
    }
  for (auto j : t.jogs)
    c.wire += (j.t2 - j.t1) / KS;
  return c;
}
bool supportsPrivateLandings(const Net &n, const vector<Seg> &runs) {
  if (n.leadCuts.empty())
    return true;
  for (const auto &term : n.terms)
    if (term.needsLanding && none_of(runs.begin(), runs.end(), [&](Seg s) {
          if (s.L != term.ioL || s.t != term.iot)
            return false;
          bool covered = contains(s, term.ioa);
          if (!covered && s.L == FLUSH) {
            auto fitted = [&](Via c) {
              if (c.k != FLUSH || c.form == ViaForm::standard || c.x != s.t || c.y != term.ioa)
                return false;
              int a = term.ioa - (c.form == ViaForm::leftM6 ? flushNear() : flushFar()) * KS;
              int b = term.ioa + (c.form == ViaForm::leftM6 ? flushFar() : flushNear()) * KS;
              return s.a - LI[FLUSH].pad <= a && s.b + LI[FLUSH].pad >= b;
            };
            covered = any_of(n.vias.begin(), n.vias.end(), fitted) ||
                      any_of(n.leadCuts.begin(), n.leadCuts.end(), fitted);
          }
          return covered && s.b - s.a + 2 * LI[s.L].pad >= rule::minLength[s.L] * KS;
        }))
      return false;
  return true;
}
bool connected(int id, const Tree &t) {
  if (t.runs.empty() || t.pins.size() != NETS[id].terms.size() || !supportsPrivateLandings(NETS[id], t.runs))
    return false;
  vector<int> parent(t.runs.size());
  iota(parent.begin(), parent.end(), 0);
  auto root = [&](int i) {
    while (i != parent[i])
      i = parent[i] = parent[parent[i]];
    return i;
  };
  bool sorted = searchByTrack(t.runs);
  auto findRun = [&](int l, int track, int a) {
    return findOnTrack(t.runs, sorted, l, track, [&](Seg s) { return contains(s, a); });
  };
  for (auto v : t.cuts) {
    int i = findRun(v.k, cross(v.k, v), along(v.k, v));
    if (i < 0)
      return false;
    if (v.k) {
      int l = v.k - 1, j = findRun(l, cross(l, v), along(l, v));
      if (j < 0)
        return false;
      parent[root(i)] = root(j);
    }
  }
  for (auto j : t.jogs) {
    int i = findRun(j.L, j.t1, j.a), k = findRun(j.L, j.t2, j.a);
    if (i < 0 || k < 0)
      return false;
    parent[root(i)] = root(k);
  }
  for (size_t u = 0; u < t.pins.size(); ++u) {
    const auto &p = NETS[id].terms[u];
    auto a = t.pins[u];
    if (p.ioL >= 0) {
      if (findRun(p.ioL, p.iot, p.ioa) < 0)
        return false;
    } else {
      if (none_of(p.refineAccess.begin(), p.refineAccess.end(), [&](Cand b) { return same(a, b); }))
        return false;
      if (a.via == 2) {
        if (findRun(0, a.x, a.y) < 0)
          return false;
        continue;
      }
      if (none_of(t.cuts.begin(), t.cuts.end(), [&](Via v) { return !v.k && v.x == a.x && v.y == a.y; }))
        return false;
    }
  }
  for (auto [u, extra] : NETS[id].additionalAccess) {
    auto primary = t.pins[u];
    int a = findRun(0, primary.x, primary.y), b = findRun(0, extra.x, extra.y);
    if (a >= 0 && b >= 0)
      parent[root(a)] = root(b);
  }
  // Stray metal also fails, even if the terminals belong to one component.
  for (int i = 1; i < int(parent.size()); ++i)
    if (root(i) != root(0))
      return false;
  return true;
}
} // namespace brx
