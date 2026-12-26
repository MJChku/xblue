// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/physical.hpp"
#include "brx/refinement.hpp"

namespace {
struct Owned {
  Rectangle r;
  int group;
  // what a jog wire's end may attach to: 0 a cut landing or pin shape
  // (the end inside it), 1 a wire or jog (the end on its centreline), 2 none
  char kind = 0;
  Wire line{};
};
// Jog wires join only the metal their end points attach to, as OpenROAD's
// wire ordering (tmg_conn) joins a wire to a run or via: an end on a run's
// or jog's centreline within its extent, or inside a cut landing or pin.
// Overlap or a shared edge alone does not join a jog.
bool onLine(Wire w, int x, int y) {
  return min(w.x1, w.x2) <= x && x <= max(w.x1, w.x2) && min(w.y1, w.y2) <= y && y <= max(w.y1, w.y2) &&
         (w.x1 == w.x2 ? x == w.x1 : y == w.y1);
}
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
// Same-layer metal connects through a shared segment of positive length
// (overlap or abutment along an edge); a shared corner point alone does not.
bool touches(Rectangle a, Rectangle b) {
  int ox = min(a.x2, b.x2) - max(a.x1, b.x1), oy = min(a.y2, b.y2) - max(a.y1, b.y1);
  return a.layer == b.layer && ox >= 0 && oy >= 0 && (ox > 0 || oy > 0);
}
// Physical layer l: 0 is the (vertical) pin layer, l > 0 routing layer l - 1.
bool horizontalLayer(int l) { return l > 0 && LI[l - 1].vert; }
Rectangle landing(int l, int x, int y, int half, int cross) {
  int width = l == 0 ? PIN.padHalf : cross;
  int dx = horizontalLayer(l) ? half : width, dy = horizontalLayer(l) ? width : half;
  return {l, x - dx, y - dy, x + dx, y + dy};
}
void addConductors(int id, const Net &net, Components &parts, vector<Owned> &local, vector<ComponentRun> *anchors,
                   vector<int> *conductors, bool joinFills, vector<pair<Wire, int>> *jogs) {
  auto output = emission(net, id);
  for (auto w : output.wires) {
    int p = LI[w.layer].ext / KS;
    int group = parts.add();
    if (conductors)
      conductors->push_back(group);
    local.push_back({{w.layer + 1, w.x1 - p, w.y1 - p, w.x2 + p, w.y2 + p}, group, 1, w});
    if (anchors) {
      bool h = LI[w.layer].vert;
      Seg s{w.layer, (h ? w.y1 : w.x1) * KS, (h ? w.x1 : w.y1) * KS, (h ? w.x2 : w.y2) * KS};
      if (onTrack(s.L, s.t))
        anchors->push_back({s, group});
    }
  }
  for (auto w : output.jogWires) {
    int p = rule::halfWidth[w.layer], group = parts.add();
    if (conductors)
      conductors->push_back(group);
    if (jogs)
      jogs->push_back({w, group});
    // joinFills (the physical union, for diagnosis): by overlap as well
    local.push_back({{w.layer + 1, w.x1 - p, w.y1 - p, w.x2 + p, w.y2 + p}, joinFills ? group : -1, 1, w});
  }
  // RECT fill joins nothing: extraction drops it, so no terminal may rely on
  // it. It is metal for the short audit only (joinFills: diagnosis).
  for (auto r : output.patches)
    local.push_back({{r.layer + 1, r.x1, r.y1, r.x2, r.y2}, joinFills ? parts.add() : -1, 2});
  for (auto v : output.cuts) {
    int group = parts.add(), x = v.y / KS, y = v.x / KS;
    if (conductors)
      conductors->push_back(group);
    if (v.form == ViaForm::alternatePin) {
      Rectangle lower{0, x - ALT.padHalf, y - ALT.padAlong, x + ALT.padHalf, y + ALT.padAlong};
      local.push_back({lower, group});
      local.push_back({landing(1, x, y, ALT.upperPad, ALT.upperCross), group});
      continue;
    }
    local.push_back({landing(v.k, x, y, rule::lowerPad[v.k], rule::lowerCross[v.k]), group});
    auto upper = landing(v.k + 1, x, y, v.form == ViaForm::enclosedM4 ? rule::halfWidth[v.k] : rule::upperPad[v.k],
                         v.form == ViaForm::enclosedM4 ? rule::halfWidth[v.k] : rule::upperCross[v.k]);
    if (v.form == ViaForm::leftM6 || v.form == ViaForm::rightM6) {
      upper.x1 = x - (v.form == ViaForm::leftM6 ? flushNear() : flushFar());
      upper.x2 = x + (v.form == ViaForm::leftM6 ? flushFar() : flushNear());
    }
    local.push_back({upper, group});
  }
}
struct Span {
  int lo, hi, c0, c1, owner;
};
class ShortAudit {
public:
  array<vector<vector<Span>>, NLMAX + 1> bins;
  ShortAudit() {
    for (int l = 0; l <= NL; ++l)
      bins[l].resize(max(DIEX, DIEY) / (KS * 64) + 4);
  }
  void add(Rectangle r, int owner) {
    bool h = horizontalLayer(r.layer);
    Span s{h ? r.x1 : r.y1, h ? r.x2 : r.y2, h ? r.y1 : r.x1, h ? r.y2 : r.x2, owner};
    for (int b = max(0, s.c0 / 64); b <= max(0, s.c1 / 64); ++b)
      bins[r.layer].at(b).push_back(s);
  }
  static void check(const vector<ShortAudit> &shards) {
    // Shards contain consecutive net IDs. Concatenating each bin in shard
    // order preserves the original sort input and the first reported short.
    for (int layer = 0; layer <= NL; ++layer) {
      size_t count = shards.front().bins[layer].size();
      vector<array<int, 4>> errors(count, {-1, -1, 0, 0});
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
        for (size_t i = 0; i < spans.size() && errors[b][0] < 0; ++i) {
          auto s = spans[i];
          for (size_t j = i + 1; j < spans.size() && spans[j].lo <= s.hi; ++j) {
            auto q = spans[j];
            if (s.owner != q.owner && s.c0 <= q.c1 && q.c0 <= s.c1) {
              errors[b] = {s.owner, q.owner, max(s.lo, q.lo), max(s.c0, q.c0)};
              break;
            }
          }
        }
      }
      for (auto [a, b, along, across] : errors)
        if (a >= 0 && getenv("BRX_SHORTDIAG"))
          for (int net : {a, b}) {
            cerr << "[short] " << NETS[net].name << " layer " << layer;
            for (auto sg : NETS[net].segs)
              if (sg.L == layer || sg.L == layer - 1)
                cerr << " L" << sg.L << ":" << sg.t / KS << ":" << sg.a / KS << "-" << sg.b / KS;
            for (auto v : NETS[net].vias)
              cerr << " v" << v.k << "@" << v.x / KS << "," << v.y / KS;
            for (auto j : NETS[net].wjogs)
              cerr << " j" << j.L << "@" << j.a / KS << ":" << j.t1 / KS << "-" << j.t2 / KS;
            cerr << "\n";
          }
      for (auto [a, b, along, across] : errors)
        if (a >= 0)
          throw runtime_error("metal contact between " + NETS[a].name + " and " + NETS[b].name + " on layer " +
                              to_string(layer) + " at " + to_string(along) + " / " + to_string(across));
    }
  }
};
bool checkNet(int id, const Net &n, ShortAudit *shorts, vector<int> *groups = nullptr,
              vector<ComponentRun> *anchors = nullptr, int *floating = nullptr, int *floatingParts = nullptr,
              vector<int> *uncontacted = nullptr, bool joinFills = false) {
  Components parts(n.terms.size());
  vector<Owned> rects;
  for (auto p : pinGeometry.at(id))
    rects.push_back({p.rect, p.terminal});
  vector<int> conductors;
  vector<pair<Wire, int>> jogs;
  addConductors(id, n, parts, rects, anchors, floating || floatingParts ? &conductors : nullptr, joinFills, &jogs);
  sort(rects.begin(), rects.end(),
       [](auto a, auto b) { return tie(a.r.layer, a.r.x1) < tie(b.r.layer, b.r.x1); });
  for (size_t i = 0; i < rects.size(); ++i) {
    const auto a = rects[i];
    if (shorts)
      shorts->add(a.r, id);
    for (size_t j = i + 1; j < rects.size() && rects[j].r.layer == a.r.layer && rects[j].r.x1 <= a.r.x2; ++j)
      if (a.group >= 0 && rects[j].group >= 0 && touches(a.r, rects[j].r))
        parts.join(a.group, rects[j].group);
  }
  for (auto [w, g] : jogs)
    for (auto [x, y] : {pair{w.x1, w.y1}, pair{w.x2, w.y2}})
      for (const auto &o : rects) {
        if (o.r.layer != w.layer + 1 || o.kind == 2)
          continue;
        bool same = o.kind == 1 && o.line.x1 == w.x1 && o.line.y1 == w.y1 && o.line.x2 == w.x2 && o.line.y2 == w.y2;
        bool at = o.kind == 1 ? !same && onLine(o.line, x, y)
                              : o.r.x1 <= x && x <= o.r.x2 && o.r.y1 <= y && y <= o.r.y2;
        if (at) {
          int other = o.group;
          if (other < 0) // another jog (strict mode keeps its rectangle out of the overlap joins)
            for (auto [v, h] : jogs)
              if (v.x1 == o.line.x1 && v.y1 == o.line.y1 && v.x2 == o.line.x2 && v.y2 == o.line.y2 && v.layer == w.layer)
                other = h;
          if (other >= 0)
            parts.join(g, other);
        }
      }
  if (uncontacted) {
    set<int> routed;
    for (const auto &r : rects)
      if (r.r.layer > 0 && r.group >= 0)
        routed.insert(parts.root(r.group));
    for (auto [w, g] : jogs)
      routed.insert(parts.root(g));
    for (int u = 0; u < int(n.terms.size()); ++u)
      if (!routed.count(parts.root(u)))
        uncontacted->push_back(u);
  }
  if (anchors)
    for (auto &line : *anchors)
      line.group = parts.root(line.group);
  if (groups)
    for (int u = 0; u < int(n.terms.size()); ++u)
      groups->push_back(parts.root(u));
  if (floating || floatingParts) {
    set<int> terminals, orphans;
    for (int u = 0; u < int(n.terms.size()); ++u)
      terminals.insert(parts.root(u));
    int count = 0;
    for (int g : conductors)
      if (!terminals.count(parts.root(g)))
        orphans.insert(parts.root(g)), ++count;
    if (floating)
      *floating = orphans.size();
    if (floatingParts)
      *floatingParts = count;
  }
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
bool rectDependent(int id, const Net &n) {
  vector<int> strict, full;
  checkNet(id, n, nullptr, &strict);
  checkNet(id, n, nullptr, &full, nullptr, nullptr, nullptr, nullptr, true);
  // two terminals in one component of the full metal but in two without RECT
  map<int, int> first; // full root -> strict root of its first terminal
  for (size_t u = 0; u < strict.size(); ++u)
    if (auto [it, fresh] = first.try_emplace(full[u], strict[u]); !fresh && it->second != strict[u])
      return true;
  return false;
}
vector<int> uncontactedPins(int id, const Net &n) {
  vector<int> pins;
  checkNet(id, n, nullptr, nullptr, nullptr, nullptr, nullptr, &pins);
  return pins;
}
bool terminalsJoined(int id, const Net &n) { return checkNet(id, n, nullptr); }
int floatingConductors(int id, const Net &n) {
  int floating = 0;
  checkNet(id, n, nullptr, nullptr, nullptr, &floating);
  return floating;
}
// Remove the runs, cuts and jogs of t that belong to emitted metal no
// terminal reaches. An element goes only when its removal lowers the count
// of terminal-free emitted shapes: removing metal never joins anything, so
// that holds only for floating metal, and the terminal components stay as
// they are. Work is spent only on nets that have floating metal.
namespace brx {
bool dropFloating(int id, Tree &t) {
  auto parts = [&](const Tree &x) {
    Net net = NETS[id];
    net.segs = x.runs;
    net.vias = x.cuts;
    net.wjogs = x.jogs;
    for (int u = 0; u < int(net.terms.size()) && u < int(x.pins.size()); ++u)
      if (net.terms[u].chosen >= 0 && net.terms[u].ioL < 0)
        net.terms[u].acc[net.terms[u].chosen] = x.pins[u];
    int count = 0;
    checkNet(id, net, nullptr, nullptr, nullptr, nullptr, &count);
    return count;
  };
  int now = parts(t);
  if (!now)
    return false;
  auto sweep = [&](auto member) {
    for (size_t i = 0; i < (t.*member).size() && now;) {
      Tree trial = t;
      (trial.*member).erase((trial.*member).begin() + i);
      int left = parts(trial);
      if (left < now) {
        t = move(trial);
        now = left;
      } else
        ++i;
    }
  };
  sweep(&Tree::runs);
  sweep(&Tree::cuts);
  sweep(&Tree::jogs);
  return true;
}
} // namespace brx
void auditLayout(bool final) {
  if (final && anyNdr)
    brx::ndrAudit("refine", false, true);
  // BRX_KEEPOPEN (diagnosis): report each disconnected terminal and go on,
  // so the layout with its opens can be written and checked.
  static const bool keepOpen = getenv("BRX_KEEPOPEN");
  const size_t count = min<size_t>(omp_get_max_threads(), max<size_t>(1, NETS.size() / 2048));
  vector<ShortAudit> shards(count);
  vector<exception_ptr> errors(count);
#pragma omp parallel for schedule(static) if(count > 1)
  for (size_t i = 0; i < count; ++i) {
    try {
      for (size_t id = NETS.size() * i / count; id < NETS.size() * (i + 1) / count; ++id)
        if (!checkNet(id, NETS[id], &shards[i])) {
          // Terminals that only RECT metal (fill, or a jog rectangle its
          // attached wire does not reach) joins: extraction drops RECT
          // patches. Compare the terminal partitions, so that this fires
          // even when another terminal is open as well.
          if (rectDependent(id, NETS[id]))
            throw runtime_error("terminal joined only through a RECT patch on " + NETS[id].name);
          if (!keepOpen)
            throw runtime_error("disconnected terminal on " + NETS[id].name);
#pragma omp critical(openReport)
          cerr << "[open] disconnected terminal on " << NETS[id].name << "\n";
        }
    } catch (...) {
      errors[i] = current_exception();
    }
  }
  for (auto &error : errors)
    if (error)
      rethrow_exception(error);
  ShortAudit::check(shards);
}
