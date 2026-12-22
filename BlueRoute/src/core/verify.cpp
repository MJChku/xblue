// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/physical.hpp"

namespace {
struct Owned {
  Rectangle r;
  int group;
};
class Components {
  vector<int> parents;

public:
  explicit Components(int n) : parents(n) { iota(parents.begin(), parents.end(), 0); }
  int add() {
    parents.push_back(parents.size());
    return parents.size() - 1;
  }
  int root(int u) {
    while (u != parents[u])
      u = parents[u] = parents[parents[u]];
    return u;
  }
  void join(int u, int v) { parents[root(u)] = root(v); }
};
bool touches(Rectangle a, Rectangle b) {
  return a.layer == b.layer && a.x1 <= b.x2 && b.x1 <= a.x2 && a.y1 <= b.y2 && b.y1 <= a.y2;
}
Rectangle landing(int l, int x, int y, int half) {
  // M1, M3, M5 and M7 are vertical in the DEF coordinate system.
  int width = l == 0 ? 9 : LI[l - 1].ext / KS;
  int dx = (l & 1) ? half : width, dy = (l & 1) ? width : half;
  return {l, x - dx, y - dy, x + dx, y + dy};
}
void addConductors(const Net &net, Components &parts, vector<Owned> &local, vector<ComponentRun> *anchors) {
  auto output = emission(net);
  for (auto w : output.wires) {
    int p = LI[w.layer].ext / KS;
    int group = parts.add();
    local.push_back({{w.layer + 1, w.x1 - p, w.y1 - p, w.x2 + p, w.y2 + p}, group});
    if (anchors) {
      bool h = LI[w.layer].vert;
      Seg s{w.layer, (h ? w.y1 : w.x1) * KS, (h ? w.x1 : w.y1) * KS, (h ? w.x2 : w.y2) * KS};
      if (onTrack(s.L, s.t))
        anchors->push_back({s, group});
    }
  }
  for (auto v : output.cuts) {
    int group = parts.add(), x = v.y / KS, y = v.x / KS;
    local.push_back({landing(v.k, x, y, asap7::lowerPadNm[v.k]), group});
    auto upper = landing(v.k + 1, x, y, v.form == ViaForm::enclosedM4 ? 12 : asap7::upperPadNm[v.k]);
    if (v.form == ViaForm::leftM6 || v.form == ViaForm::rightM6) {
      upper.x1 = x - (v.form == ViaForm::leftM6 ? 12 : 34);
      upper.x2 = x + (v.form == ViaForm::leftM6 ? 34 : 12);
    }
    local.push_back({upper, group});
  }
}
struct Span {
  int lo, hi, c0, c1, owner;
};
class ShortAudit {
public:
  array<vector<vector<Span>>, 7> bins;
  ShortAudit() {
    for (int l = 0; l < 7; ++l)
      bins[l].resize(max(DIEX, DIEY) / (KS * 64) + 4);
  }
  void add(Rectangle r, int owner) {
    bool h = r.layer % 2;
    Span s{h ? r.x1 : r.y1, h ? r.x2 : r.y2, h ? r.y1 : r.x1, h ? r.y2 : r.x2, owner};
    for (int b = max(0, s.c0 / 64); b <= max(0, s.c1 / 64); ++b)
      bins[r.layer].at(b).push_back(s);
  }
  static void check(const vector<ShortAudit> &shards) {
    // Shards contain consecutive net IDs. Concatenating each bin in shard
    // order preserves the original sort input and the first reported short.
    for (int layer = 0; layer < 7; ++layer) {
      size_t count = shards.front().bins[layer].size();
      vector<pair<int, int>> errors(count, {-1, -1});
#pragma omp parallel for schedule(dynamic, 16) if(shards.size() > 1)
      for (size_t b = 0; b < count; ++b) {
        size_t size = 0;
        for (const auto &shard : shards)
          size += shard.bins[layer][b].size();
        vector<Span> spans;
        spans.reserve(size);
        for (const auto &shard : shards) {
          const auto &part = shard.bins[layer][b];
          spans.insert(spans.end(), part.begin(), part.end());
        }
        sort(spans.begin(), spans.end(), [](auto a, auto b) { return a.lo < b.lo; });
        for (size_t i = 0; i < spans.size() && errors[b].first < 0; ++i) {
          auto s = spans[i];
          for (size_t j = i + 1; j < spans.size() && spans[j].lo <= s.hi; ++j) {
            auto q = spans[j];
            if (s.owner != q.owner && s.c0 <= q.c1 && q.c0 <= s.c1) {
              errors[b] = {s.owner, q.owner};
              break;
            }
          }
        }
      }
      for (auto [a, b] : errors)
        if (a >= 0)
          throw runtime_error("metal contact between " + NETS[a].name + " and " + NETS[b].name);
    }
  }
};
bool checkNet(int id, const Net &n, ShortAudit *shorts, vector<int> *groups = nullptr,
              vector<ComponentRun> *anchors = nullptr) {
  Components parts(n.terms.size());
  vector<Owned> rects;
  for (auto p : pinGeometry.at(id))
    rects.push_back({p.rect, p.terminal});
  addConductors(n, parts, rects, anchors);
  sort(rects.begin(), rects.end(),
       [](auto a, auto b) { return tie(a.r.layer, a.r.x1) < tie(b.r.layer, b.r.x1); });
  for (size_t i = 0; i < rects.size(); ++i) {
    const auto a = rects[i];
    if (shorts)
      shorts->add(a.r, id);
    for (size_t j = i + 1; j < rects.size() && rects[j].r.layer == a.r.layer && rects[j].r.x1 <= a.r.x2; ++j)
      if (touches(a.r, rects[j].r))
        parts.join(a.group, rects[j].group);
  }
  if (anchors)
    for (auto &line : *anchors)
      line.group = parts.root(line.group);
  if (groups)
    for (int u = 0; u < int(n.terms.size()); ++u)
      groups->push_back(parts.root(u));
  for (int u = 1; u < int(n.terms.size()); ++u)
    if (parts.root(u) != parts.root(0))
      return false;
  return true;
}
} // namespace

vector<ComponentRun> componentRuns(int id, const Net &n) {
  vector<ComponentRun> lines;
  checkNet(id, n, nullptr, nullptr, &lines);
  return lines;
}
vector<int> terminalGroups(int id, const Net &net) {
  vector<int> groups;
  checkNet(id, net, nullptr, &groups);
  return groups;
}
bool terminalsJoined(int id, const Net &n) { return checkNet(id, n, nullptr); }
void auditLayout() {
  const size_t count = min<size_t>(omp_get_max_threads(), max<size_t>(1, NETS.size() / 2048));
  vector<ShortAudit> shards(count);
  vector<exception_ptr> errors(count);
#pragma omp parallel for schedule(static) if(count > 1)
  for (size_t i = 0; i < count; ++i) {
    try {
      for (size_t id = NETS.size() * i / count; id < NETS.size() * (i + 1) / count; ++id)
        if (!checkNet(id, NETS[id], &shards[i]))
          throw runtime_error("disconnected terminal on " + NETS[id].name);
    } catch (...) {
      errors[i] = current_exception();
    }
  }
  for (auto &error : errors)
    if (error)
      rethrow_exception(error);
  ShortAudit::check(shards);
}
