// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/constructor.hpp"
#include "brx/polygon_fit.hpp"

namespace {
using Endpoint = pair<int, int>;
struct AccessBox {
  int x0 = INT_MAX, y0 = INT_MAX, x1 = INT_MIN, y1 = INT_MIN;
  void point(int x, int y) {
    x0 = min(x0, x);
    x1 = max(x1, x);
    y0 = min(y0, y);
    y1 = max(y1, y);
  }
  void span(Seg s, int lo, int hi) {
    if (LI[s.L].vert) {
      point(s.t, lo);
      point(s.t, hi);
    } else {
      point(lo, s.t);
      point(hi, s.t);
    }
  }
};
struct Escape {
  Cand pin;
  int column = -1;
  array<Seg, 2> runs;
};
bool fitAccess(int id, Cand pin, int radius, Escape &escape, AccessBox *reads) {
  if (reads)
    reads->point(pin.x, pin.y);
  if (pin.via != 2 && CUT[0].check(pin.x, pin.y, id) < 0)
    return false;
  vector<int> tracks;
  int pitch = LI[1].tp;
  for (int v = trackCeil(1, pin.y - radius * pitch); onTrack(1, v) && v <= pin.y + radius * pitch;
       v = trackStep(1, v, 1))
    tracks.push_back(v);
  stable_sort(tracks.begin(), tracks.end(), [&](int a, int b) { return abs(a - pin.y) < abs(b - pin.y); });
  static const brx::Patch empty;
  brx::Patch proposal;
  auto &tree = proposal[id];
  brx::View view{empty, proposal, true};
  for (int tr : tracks) {
    if (reads)
      reads->point(pin.x, tr);
    if (CUT[1].check(pin.x, tr, id) < 0)
      continue;
    tree.cuts = {{1, pin.x, tr}};
    if (!pin.via)
      tree.cuts.push_back({0, pin.x, pin.y});
    tree.runs = {{0, pin.x, min(pin.y, tr), max(pin.y, tr)}, {1, tr, pin.x, pin.x}};
    bool ok = true;
    for (auto &s : tree.runs) {
      pair<int, int> span{s.a - LI[s.L].pad, s.b + LI[s.L].pad};
      ok = brx::fitPolygon(id, s, view, true, reads ? &span : nullptr);
      if (reads)
        reads->span(s, span.first, span.second);
      if (!ok || !OCC[s.L].isFree(s.t, s.a - LI[s.L].pad, s.b + LI[s.L].pad, id)) {
        ok = false;
        break;
      }
    }
    if (ok && brx::addedWindowErrors(id, tree, view).empty()) {
      escape = {pin, tr, {tree.runs[0], tree.runs[1]}};
      return true;
    }
  }
  return false;
}
Escape proposeAccess(Endpoint e, AccessBox *reads = nullptr) {
  Escape choice{};
  for (int radius : {2, 4, 8})
    for (auto a : NETS[e.first].terms[e.second].refineAccess)
      if (fitAccess(e.first, a, radius, choice, reads))
        return choice;
  return choice;
}
void installAccess(Endpoint e, const Escape &choice) {
  auto [id, u] = e;
  auto &term = NETS[id].terms[u];
  auto pin = choice.pin;
  for (auto s : choice.runs) {
    int lo = s.a - LI[s.L].pad, hi = s.b + LI[s.L].pad;
    OCC[s.L].add(s.t, lo, hi, id);
    term.resv.push_back({s.L, s.t, lo, hi});
  }
  term.escapeColumn = choice.column;
  CUT[1].add(pin.x, choice.column, id, true);
  term.acc.assign(1, pin);
  if (!pin.via)
    CUT[0].add(pin.x, pin.y, id, true);
  OCC[0].add(pin.x, pin.y - LI[0].pad, pin.y + LI[0].pad, id);
}
bool selectAccess(Endpoint e) {
  auto choice = proposeAccess(e);
  if (choice.column < 0)
    return false;
  installAccess(e, choice);
  return true;
}
void releaseAccess(Endpoint e) {
  auto [id, u] = e;
  auto &t = NETS[id].terms[u];
  for (auto q : t.resv)
    OCC[q[0]].del(q[1], q[2], q[3], id);
  auto a = t.acc.front();
  CUT[1].del(a.x, t.escapeColumn, id, true);
  t.escapeColumn = -1;
  if (a.via == 0)
    CUT[0].del(a.x, a.y, e.first, true);
  OCC[0].del(a.x, a.y - LI[0].pad, a.y + LI[0].pad, id);
  t.resv.clear();
}
struct SavedAccess {
  Endpoint e;
  int column;
  Cand pin;
  vector<array<int, 4>> claims;
  explicit SavedAccess(Endpoint endpoint) : e(endpoint) {
    auto &t = NETS[e.first].terms[e.second];
    pin = t.acc.front();
    column = t.escapeColumn;
    claims = t.resv;
    releaseAccess(e);
  }
  void restore() {
    auto &t = NETS[e.first].terms[e.second];
    t.acc = {pin};
    t.resv = claims;
    t.escapeColumn = column;
    CUT[1].add(pin.x, column, e.first, true);
    if (pin.via == 0)
      CUT[0].add(pin.x, pin.y, e.first, true);
    for (auto q : claims)
      OCC[q[0]].add(q[1], q[2], q[3], e.first);
    OCC[0].add(pin.x, pin.y - LI[0].pad, pin.y + LI[0].pad, e.first);
  }
};
// Exchange provisional escapes only. Failed trials restore every original interval.
bool exchangeAccess(Endpoint e, const vector<Endpoint> &assigned) {
  const auto &want = NETS[e.first].terms[e.second];
  vector<Endpoint> neighbors;
  for (auto other : assigned) {
    const auto &t = NETS[other.first].terms[other.second];
    auto pin = t.acc.front();
    if (any_of(want.refineAccess.begin(), want.refineAccess.end(),
               [&](Cand a) { return abs(a.x - pin.x) <= 2 * LI[0].tp && abs(a.y - pin.y) <= 8 * LI[1].tp; }))
      neighbors.push_back(other);
  }
  auto tryGroup = [&](const vector<Endpoint> &group) {
    vector<SavedAccess> saved;
    for (auto other : group)
      saved.emplace_back(other);
    vector<Endpoint> selected;
    if (selectAccess(e)) {
      selected.push_back(e);
      for (auto other : group) {
        if (!selectAccess(other))
          break;
        selected.push_back(other);
      }
      if (selected.size() == group.size() + 1)
        return true;
    }
    for (auto other : selected)
      releaseAccess(other);
    for (auto &old : saved)
      old.restore();
    return false;
  };
  for (auto a : neighbors)
    if (tryGroup({a}))
      return true;
  for (size_t i = 0; i < neighbors.size(); ++i)
    for (size_t j = i + 1; j < neighbors.size(); ++j)
      if (tryGroup({neighbors[i], neighbors[j]}))
        return true;
  return !neighbors.empty() && tryGroup(neighbors);
}
} // namespace
void assignAccess() {
  // Access count is the only priority key. Appending in input order
  // preserves all ties without repeated pointer chasing in a comparison sort.
  vector<vector<Endpoint>> byCount;
  for (int id = 0; id < int(NETS.size()); ++id)
    for (int u = 0; u < int(NETS[id].terms.size()); ++u) {
      size_t count = NETS[id].terms[u].acc.size();
      if (!count)
        continue;
      if (count >= byCount.size())
        byCount.resize(count + 1);
      byCount[count].emplace_back(id, u);
    }
#pragma omp parallel for schedule(static) if(NETS.size() >= 256)
  for (int id = 0; id < int(NETS.size()); ++id)
    for (int u = 0; u < int(NETS[id].terms.size()); ++u) {
      auto &term = NETS[id].terms[u];
      for (auto a : term.acc)
        if (onTrack(0, a.x) && brx::pinViewSafe(id, u, a))
          term.refineAccess.push_back(a);
      stable_partition(term.refineAccess.begin(), term.refineAccess.end(), [](Cand a) {
        return !brx::boundarySide(a.x / KS, 9, 14, true);
      });
    }
  r2on = true;
  vector<Endpoint> assigned;
  constexpr int shift = 12, batch = 512;
  int ny = (DIEY >> shift) + 1;
  vector<unsigned> dirty(size_t((DIEX >> shift) + 1) * ny);
  unsigned epoch = 0;
  // A query can inspect the adjacent track, end-spacing halo and the
  // complete edge bucket of an interval scan. Track every attempted fit,
  // including rejected candidates and transient extensions.
  int guard = (1 << BSH) + max({4096, 2 * LI[0].tp, 2 * LI[1].tp});
  auto cells = [&](AccessBox box, int margin, auto visit) {
    if (box.x0 > box.x1)
      return false;
    int x0 = max(0, box.x0 - margin) >> shift, x1 = min(DIEX, box.x1 + margin) >> shift;
    int y0 = max(0, box.y0 - margin) >> shift, y1 = min(DIEY, box.y1 + margin) >> shift;
    for (int x = x0; x <= x1; ++x)
      for (int y = y0; y <= y1; ++y)
        if (visit(dirty[size_t(x) * ny + y]))
          return true;
    return false;
  };
  for (const auto &group : byCount)
    for (size_t first = 0; first < group.size(); first += batch) {
      int count = min<size_t>(batch, group.size() - first);
      array<Escape, batch> proposals;
      array<AccessBox, batch> reads;
      bool speculate = count >= 64 && omp_get_max_threads() > 1;
      if (speculate) {
#pragma omp parallel for schedule(static)
        for (int j = 0; j < count; ++j)
          proposals[j] = proposeAccess(group[first + j], &reads[j]);
      }
      ++epoch;
      for (int j = 0; j < count; ++j) {
        auto e = group[first + j];
        bool stale = !speculate || cells(reads[j], guard, [&](unsigned mark) { return mark == epoch; });
        auto choice = stale ? proposeAccess(e) : proposals[j];
        if (choice.column >= 0) {
          installAccess(e, choice);
          if (speculate) {
            AccessBox written;
            for (auto s : choice.runs)
              written.span(s, s.a - LI[s.L].pad, s.b + LI[s.L].pad);
            written.point(choice.pin.x, choice.pin.y - LI[0].pad);
            written.point(choice.pin.x, choice.pin.y + LI[0].pad);
            written.point(choice.pin.x, choice.column);
            cells(written, 0, [&](unsigned &mark) { mark = epoch; return false; });
          }
        } else {
          if (!exchangeAccess(e, assigned))
            throw runtime_error("cannot reserve a legal M2 stub and M3 landing on " + NETS[e.first].name +
                                ", terminal " + to_string(e.second));
          // Exchanges may also move a previously assigned terminal.
          speculate = false;
        }
        assigned.push_back(e);
      }
    }
  cerr << "[pa] reserved DRC-fitted escapes on both layers for " << assigned.size() << " terminals\n";
}
