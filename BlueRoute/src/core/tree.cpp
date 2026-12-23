// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/refinement.hpp"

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
  t.runs = mergeRuns(move(t.runs));
}
Cost cost(const Tree &t) {
  Cost c{0, (long long)t.cuts.size()};
  for (auto s : t.runs)
    if (s.a != s.b) {
      int margin = LI[s.L].pad - LI[s.L].ext;
      c.wire += (s.b + margin) / KS - (s.a - margin) / KS;
    }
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
          if (!covered && s.L == 4) {
            auto fitted = [&](Via c) {
              if (c.k != 4 || c.form == ViaForm::standard || c.x != s.t || c.y != term.ioa)
                return false;
              int a = term.ioa - (c.form == ViaForm::leftM6 ? 12 : 34) * KS;
              int b = term.ioa + (c.form == ViaForm::leftM6 ? 34 : 12) * KS;
              return s.a - LI[4].pad <= a && s.b + LI[4].pad >= b;
            };
            covered = any_of(n.vias.begin(), n.vias.end(), fitted) ||
                      any_of(n.leadCuts.begin(), n.leadCuts.end(), fitted);
          }
          return covered && s.b - s.a + 2 * LI[s.L].pad >= asap7::minLengthNm[s.L] * KS;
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
  auto findRun = [&](int l, int track, int a) {
    for (size_t i = 0; i < t.runs.size(); ++i) {
      auto s = t.runs[i];
      if (s.L == l && s.t == track && contains(s, a))
        return int(i);
    }
    return -1;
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
