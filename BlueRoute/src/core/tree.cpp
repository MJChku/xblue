// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/refinement.hpp"

namespace brx {
vector<Seg> mergeRuns(vector<Seg> runs) {
  sort(runs.begin(), runs.end(), [](auto a, auto b) { return key(a) < key(b); });
  vector<Seg> result;
  for (auto s : runs) {
    if (!result.empty()) {
      auto &p = result.back();
      if (p.L == s.L && p.t == s.t && s.a - p.b < 2 * LI[s.L].pad + LI[s.L].S) {
        p.b = max(s.b, p.b);
        continue;
      }
    }
    result.push_back(s);
  }
  return result;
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
bool connected(int id, const Tree &t) {
  if (t.runs.empty() || t.pins.size() != NETS[id].terms.size())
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
      if (none_of(t.cuts.begin(), t.cuts.end(), [&](Via v) { return !v.k && v.x == a.x && v.y == a.y; }))
        return false;
    }
  }
  // Stray metal also fails, even if the terminals belong to one component.
  for (int i = 1; i < int(parent.size()); ++i)
    if (root(i) != root(0))
      return false;
  return true;
}
} // namespace brx
