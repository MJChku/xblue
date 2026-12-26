// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/moves.hpp"

namespace brx {
namespace {
struct Contact {
  int run, at;
  bool pin = false;
};
struct Edge {
  int a, b, weight, layer;
}; // -1 wire, >=0 cut, -2-layer bridge
class ContactGraph {
  const Tree &tree;
  int id;
  vector<Contact> sites;
  vector<vector<std::pair<int, int>>> byRun; // (position, site) per run, sorted
  vector<Edge> edges;
  int site(int run, int a) {
    auto &line = byRun[run];
    auto it = lower_bound(line.begin(), line.end(), a, [](const std::pair<int, int> &p, int x) { return p.first < x; });
    if (it != line.end() && it->first == a)
      return it->second;
    int n = int(sites.size());
    line.insert(it, {a, n});
    sites.push_back({run, a});
    return n;
  }
  int locate(int l, int tr, int a) {
    for (int i = 0; i < int(tree.runs.size()); ++i) {
      auto s = tree.runs[i];
      if (s.L == l && s.t == tr && contains(s, a))
        return site(i, a);
    }
    return -1;
  }
  bool extends(Seg s, int a) const {
    return contains(s, a) || OCC[s.L].isFree(s.t, min(a, s.a) - LI[s.L].pad, max(a, s.b) + LI[s.L].pad, id);
  }
  bool contacts() {
    for (auto v : tree.cuts) {
      int up = locate(v.k, cross(v.k, v), along(v.k, v));
      if (up < 0)
        return false;
      if (!v.k)
        sites[up].pin = true;
      else {
        int l = v.k - 1, dn = locate(l, cross(l, v), along(l, v));
        if (dn < 0)
          return false;
        edges.push_back({up, dn, rule::viaWeight[v.k] * rule::viaCost * KS, v.k});
      }
    }
    for (const auto &p : NETS[id].terms)
      if (p.ioL >= 0) {
        int n = locate(p.ioL, p.iot, p.ioa);
        if (n < 0)
          return false;
        sites[n].pin = true;
      }
    return true;
  }
  void shortcuts(int radius) {
    for (int i = 0; i < int(tree.runs.size()); ++i)
      for (int j = 0; j < i; ++j) {
        auto a = tree.runs[i], b = tree.runs[j];
        if (abs(a.L - b.L) == 1) {
          int d = max({0, a.a - b.t, b.t - a.b}) + max({0, b.a - a.t, a.t - b.b});
          if (d > radius || !extends(a, b.t) || !extends(b, a.t))
            continue;
          auto v = crossing(max(a.L, b.L), a.L, a.t, b.t);
          if (CUT[v.k].check(v.x, v.y, id) == 0)
            edges.push_back({site(i, b.t), site(j, a.t), rule::viaWeight[v.k] * rule::viaCost * KS, v.k});
        } else if (a.L == b.L && a.t == b.t) {
          if (b.a > a.a)
            continue; // canonical runs sorted by position
          if (a.a - b.b <= radius && extends(b, a.a))
            edges.push_back({site(i, a.a), site(j, b.b), a.a - b.b, -1});
        } else if (a.L == b.L && abs(a.t - b.t) <= radius) {
          int lo = max(a.a, b.a), hi = min(a.b, b.b);
          if (hi < lo)
            continue;
          for (int l : {a.L - 1, a.L + 1})
            if (l >= 0 && l < NL) {
              for (int tr : {trackCeil(l, lo), trackFloor(l, hi), trackFloor(l, (lo + hi) / 2)}) {
                if (tr < lo || tr > hi || !onTrack(l, tr) ||
                    !OCC[l].isFree(tr, min(a.t, b.t) - LI[l].pad, max(a.t, b.t) + LI[l].pad, id))
                  continue;
                int cut = max(a.L, l);
                auto u = crossing(cut, a.L, a.t, tr), v = crossing(cut, b.L, b.t, tr);
                if (CUT[cut].check(u.x, u.y, id) < 0 || CUT[cut].check(v.x, v.y, id) < 0)
                  continue;
                edges.push_back({site(i, tr), site(j, tr), abs(a.t - b.t) + 2 * rule::viaCost * KS, -2 - l});
              }
            }
        }
      }
  }

public:
  ContactGraph(int owner, const Tree &t) : tree(t), id(owner), byRun(t.runs.size()) {}
  Tree simplify(int radius) {
    if (!contacts())
      return {};
    shortcuts(radius);
    for (auto &line : byRun) {
      for (size_t q = 1; q < line.size(); ++q)
        edges.push_back({line[q - 1].second, line[q].second, line[q].first - line[q - 1].first, -1});
    }
    stable_sort(edges.begin(), edges.end(), [](auto x, auto y) { return x.weight < y.weight; });
    vector<int> parent(sites.size()), degree(sites.size());
    iota(parent.begin(), parent.end(), 0);
    auto root = [&](int x) {
      while (x != parent[x])
        x = parent[x] = parent[parent[x]];
      return x;
    };
    vector<bool> kept(edges.size());
    for (int i = 0; i < int(edges.size()); ++i) {
      auto e = edges[i];
      int a = root(e.a), b = root(e.b);
      if (a == b)
        continue;
      parent[a] = b;
      kept[i] = true;
      ++degree[e.a];
      ++degree[e.b];
    }
    // Kept edges of each site in edge order, flat.
    vector<int> start(sites.size() + 1), adj;
    for (size_t i = 0; i < sites.size(); ++i)
      start[i + 1] = start[i] + degree[i];
    adj.resize(start.back());
    {
      vector<int> fill(start.begin(), start.end() - 1);
      for (int i = 0; i < int(edges.size()); ++i)
        if (kept[i])
          adj[fill[edges[i].a]++] = i, adj[fill[edges[i].b]++] = i;
    }
    vector<int> leaves;
    for (int i = 0; i < int(sites.size()); ++i)
      if (degree[i] == 1 && !sites[i].pin)
        leaves.push_back(i);
    while (!leaves.empty()) {
      int u = leaves.back();
      leaves.pop_back();
      for (int q = start[u]; q < start[u + 1]; ++q)
        if (int j = adj[q]; kept[j]) {
          kept[j] = false;
          auto e = edges[j];
          int v = e.a == u ? e.b : e.a;
          if (--degree[v] == 1 && !sites[v].pin)
            leaves.push_back(v);
        }
    }
    Tree t;
    t.pins = tree.pins;
    for (auto v : tree.cuts)
      if (!v.k)
        t.cuts.push_back(v);
    for (auto u : sites)
      if (u.pin) {
        auto s = tree.runs[u.run];
        t.runs.push_back({s.L, s.t, u.at, u.at});
      }
    for (int i = 0; i < int(edges.size()); ++i)
      if (kept[i]) {
        auto e = edges[i];
        auto u = sites[e.a], v = sites[e.b];
        auto a = tree.runs[u.run], b = tree.runs[v.run];
        if (e.layer == -1)
          t.runs.push_back({a.L, a.t, min(u.at, v.at), max(u.at, v.at)});
        else if (e.layer >= 0)
          t.cuts.push_back(crossing(e.layer, a.L, a.t, u.at));
        else {
          int l = -2 - e.layer;
          t.runs.push_back({l, u.at, min(a.t, b.t), max(a.t, b.t)});
          t.cuts.push_back(crossing(max(l, a.L), a.L, a.t, u.at));
          t.cuts.push_back(crossing(max(l, b.L), b.L, b.t, v.at));
        }
      }
    canonical(t);
    return t;
  }
};
} // namespace
Tree shortcut(int id, const Tree &t, int radius) { return ContactGraph(id, t).simplify(radius); }
} // namespace brx
