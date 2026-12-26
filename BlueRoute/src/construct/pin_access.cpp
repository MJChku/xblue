// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/constructor.hpp"
#include "brx/polygon_fit.hpp"
#include "brx/route_windows.hpp"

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
};
struct Escape {
  Cand pin;
  int column = -1;
  array<Seg, 2> runs;
  bool spare = false;
};
// The last resort of an exchange: pads sticking out of the pins (Term::
// spareAccess). Those in use keep the pin spacing between nets.
bool useSpares = false;
map<Endpoint, Cand> spareHeld;
bool spareClear(Endpoint e, Cand c) {
  if (!brx::pinViewSafe(e.first, e.second, c))
    return false;
  long long s = PIN.spacing * KS;
  for (auto &[other, o] : spareHeld) {
    long long across = 1LL * (pinPadAcross(o.alt) + pinPadAcross(c.alt)) * KS,
              along = 1LL * (pinPadAlong(o.alt) + pinPadAlong(c.alt)) * KS;
    long long gy = max(0LL, abs(o.x - c.x) - along), gx = max(0LL, abs(o.y - c.y) - across);
    if (other.first != e.first && gx * gx + gy * gy < s * s)
      return false;
  }
  return true;
}
// The escape from a pin cut to one layer-1 track. With a box, a fit that
// reads beyond it sets `outside`. `proposal` holds only the net's tree,
// reused across the tracks of one pin.
bool fitEscape(int id, Cand pin, int tr, Escape &escape, const AccessBox *box, bool &outside, brx::Patch &proposal) {
  if (CUT[1].check(pin.x, tr, id) < 0)
    return false;
  static const brx::Patch empty;
  auto &tree = proposal[id];
  brx::View view{empty, proposal, true};
  tree.cuts = {{1, pin.x, tr}};
  if (!pin.via)
    tree.cuts.push_back({0, pin.x, pin.y});
  tree.runs = {{0, pin.x, min(pin.y, tr), max(pin.y, tr)}, {1, tr, pin.x, pin.x}};
  for (auto &s : tree.runs) {
    pair<int, int> span{s.a - LI[s.L].pad, s.b + LI[s.L].pad};
    pair<int, int> limits;
    if (box)
      limits = LI[s.L].vert ? pair{box->y0, box->y1} : pair{box->x0, box->x1};
    bool ok = brx::fitPolygon(id, s, view, true, box ? &span : nullptr, box ? &limits : nullptr);
    if (box && (span.first < limits.first || span.second > limits.second)) {
      outside = true;
      return false;
    }
    if (!ok || !OCC[s.L].isFree(s.t, s.a - LI[s.L].pad, s.b + LI[s.L].pad, id))
      return false;
  }
  if (!brx::addedWindowErrors(id, tree, view).empty())
    return false;
  escape = {pin, tr, {tree.runs[0], tree.runs[1]}};
  return true;
}
// Layer-1 tracks within `radius` pitches of the pin cut, nearest first.
vector<int> escapeTracks(Cand pin, int radius) {
  vector<int> tracks;
  int pitch = LI[1].tp;
  for (int v = trackCeil(1, pin.y - radius * pitch); onTrack(1, v) && v <= pin.y + radius * pitch;
       v = trackStep(1, v, 1))
    tracks.push_back(v);
  stable_sort(tracks.begin(), tracks.end(), [&](int a, int b) { return abs(a - pin.y) < abs(b - pin.y); });
  return tracks;
}
bool fitAccess(int id, Cand pin, int radius, Escape &escape, const AccessBox *box, bool &outside) {
  if (pin.via != 2 && CUT[0].check(pin.x, pin.y, id) < 0)
    return false;
  brx::Patch proposal;
  for (int tr : escapeTracks(pin, radius))
    if (fitEscape(id, pin, tr, escape, box, outside, proposal))
      return true;
    else if (outside)
      return false;
  return false;
}
Escape proposeAccess(Endpoint e, const AccessBox *box = nullptr) {
  Escape choice{};
  bool outside = false;
  for (int radius : {2, 4, 8})
    for (auto a : NETS[e.first].terms[e.second].refineAccess)
      if (fitAccess(e.first, a, radius, choice, box, outside) || outside)
        return choice;
  if (useSpares)
    for (int radius : {2, 4, 8})
      for (auto a : spareAccess(e.first, e.second))
        if (spareClear(e, a) && fitAccess(e.first, a, radius, choice, box, outside)) {
          choice.spare = true;
          return choice;
        } else if (outside)
          return choice;
  return choice;
}
void holdSpare(Endpoint e, Cand pin) {
  spareHeld[e] = pin;
  NETS[e.first].terms[e.second].refineAccess.push_back(pin);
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
  if (choice.spare)
    holdSpare(e, pin);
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
  if (auto it = spareHeld.find(e); it != spareHeld.end()) {
    auto &r = t.refineAccess;
    auto at = find_if(r.rbegin(), r.rend(), [&](Cand c) { return brx::same(c, it->second); });
    r.erase(next(at).base());
    spareHeld.erase(it);
  }
}
struct SavedAccess {
  Endpoint e;
  int column;
  Cand pin;
  vector<array<int, 4>> claims;
  bool spare;
  explicit SavedAccess(Endpoint endpoint) : e(endpoint) {
    auto &t = NETS[e.first].terms[e.second];
    spare = spareHeld.count(e);
    pin = t.acc.front();
    column = t.escapeColumn;
    claims = t.resv;
    releaseAccess(e);
  }
  void restore() {
    auto &t = NETS[e.first].terms[e.second];
    t.acc.assign(1, pin);
    t.resv = claims;
    t.escapeColumn = column;
    CUT[1].add(pin.x, column, e.first, true);
    if (pin.via == 0)
      CUT[0].add(pin.x, pin.y, e.first, true);
    for (auto q : claims)
      OCC[q[0]].add(q[1], q[2], q[3], e.first);
    OCC[0].add(pin.x, pin.y - LI[0].pad, pin.y + LI[0].pad, e.first);
    if (spare)
      holdSpare(e, pin);
  }
};
// Exchange provisional escapes only. Failed trials restore every original interval.
bool exchangeOnce(Endpoint e, const vector<Endpoint> &assigned) {
  // A spare may fit beside the neighbours as they are.
  if (useSpares && selectAccess(e))
    return true;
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
  if (!neighbors.empty() && tryGroup(neighbors))
    return true;
  // Every escape of this pin against each neighbour's re-chosen one.
  for (auto a : neighbors) {
    SavedAccess saved(a);
    for (auto pin : want.refineAccess) {
      if (pin.via != 2 && CUT[0].check(pin.x, pin.y, e.first) < 0)
        continue;
      brx::Patch proposal;
      for (int tr : escapeTracks(pin, 8)) {
        Escape escape;
        bool outside = false;
        if (!fitEscape(e.first, pin, tr, escape, nullptr, outside, proposal))
          continue;
        installAccess(e, escape);
        if (selectAccess(a))
          return true;
        releaseAccess(e);
      }
    }
    saved.restore();
  }
  return false;
}
// The last resort: the terminal and every assigned neighbour re-choose
// jointly (depth-first, the member with the fewest fitting escapes next,
// shortest stubs first), spares included.
bool jointAccess(Endpoint e, const vector<Endpoint> &assigned) {
  const auto &want = NETS[e.first].terms[e.second];
  auto near = [&](const Term &t) {
    auto pin = t.acc.front();
    for (const auto *list : {&want.refineAccess, &spareAccess(e.first, e.second)})
      for (auto a : *list)
        if (abs(a.x - pin.x) <= 2 * LI[0].tp && abs(a.y - pin.y) <= 8 * LI[1].tp)
          return true;
    return false;
  };
  vector<Endpoint> group{e};
  for (auto other : assigned)
    if (near(NETS[other.first].terms[other.second]))
      group.push_back(other);
  vector<SavedAccess> saved;
  for (size_t g = 1; g < group.size(); ++g)
    saved.emplace_back(group[g]);
  vector<char> placed(group.size(), 0);
  long budget = 200000;
  auto options = [&](Endpoint m) {
    vector<pair<long long, Escape>> fit;
    const auto &t = NETS[m.first].terms[m.second];
    for (bool spare : {false, true})
      for (auto pin : spare ? spareAccess(m.first, m.second) : t.refineAccess) {
        if (pin.via != 2 && CUT[0].check(pin.x, pin.y, m.first) < 0)
          continue;
        if (spare && !spareClear(m, pin))
          continue;
        for (int tr : escapeTracks(pin, 8)) {
          --budget;
          Escape escape;
          bool outside = false;
          brx::Patch proposal;
          if (!fitEscape(m.first, pin, tr, escape, nullptr, outside, proposal))
            continue;
          escape.spare = spare;
          fit.push_back({2LL * abs(tr - pin.y) + spare, escape});
        }
      }
    stable_sort(fit.begin(), fit.end(), [](const auto &a, const auto &b) { return a.first < b.first; });
    return fit;
  };
  function<bool()> search = [&]() {
    int best = -1;
    vector<pair<long long, Escape>> bestFit;
    for (size_t g = 0; g < group.size(); ++g) {
      if (placed[g])
        continue;
      auto fit = options(group[g]);
      if (fit.empty() || budget <= 0)
        return false;
      if (best < 0 || fit.size() < bestFit.size())
        best = int(g), bestFit = move(fit);
    }
    if (best < 0)
      return true;
    for (auto &[cost, escape] : bestFit) {
      installAccess(group[best], escape);
      placed[best] = 1;
      if (search())
        return true;
      placed[best] = 0;
      releaseAccess(group[best]);
      if (budget <= 0)
        return false;
    }
    return false;
  };
  r2margin = false;
  bool found = search();
  r2margin = true;
  if (found)
    return true;
  for (auto &old : saved)
    old.restore();
  return false;
}
bool exchangeAccess(Endpoint e, const vector<Endpoint> &assigned) {
  if (exchangeOnce(e, assigned))
    return true;
  useSpares = true;
  bool done = exchangeOnce(e, assigned);
  useSpares = false;
  return done || jointAccess(e, assigned);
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
  constexpr size_t batch = 16384;
  for (const auto &group : byCount)
    for (size_t first = 0; first < group.size(); first += batch) {
      int count = min(batch, group.size() - first);
      vector<AccessBox> boxes(count);
      vector<char> installed(count);
      vector<vector<Cand>> previous(count);
      auto bounds = [&](int j) {
        auto [id, u] = group[first + j];
        auto &b = boxes[j];
        for (auto a : NETS[id].terms[u].refineAccess)
          b.point(a.x, a.y);
        if (b.x0 > b.x1)
          b.point(0, 0);
        // Allow every trial column, plus headroom for min-area extensions.
        int reach = 8 * LI[1].tp + 4096;
        b.x0 -= 4096;
        b.x1 += 4096;
        b.y0 -= reach;
        b.y1 += reach;
        auto read = b;
        // Immutable private lead cuts are also inspected by the worker rule.
        for (auto v : NETS[id].leadCuts)
          read.point(v.x, v.y);
        const int guard = (1 << BSH) + max(4096, int(13LL * max(LI[0].tp, LI[1].tp) / 10));
        return array<int, 4>{read.x0 - guard, read.y0 - guard, read.x1 + guard, read.y1 + guard};
      };
      if (count >= 64 && omp_get_max_threads() > 1) {
        routeWindows<16>(count, omp_get_max_threads(), bounds, [&](int j) {
          auto e = group[first + j];
          auto choice = proposeAccess(e, &boxes[j]);
          if (choice.column < 0)
            return;
          previous[j].swap(NETS[e.first].terms[e.second].acc);
          installAccess(e, choice);
          installed[j] = 1;
        });
        if (all_of(installed.begin(), installed.end(), [](char v) { return v; })) {
          assigned.insert(assigned.end(), group.begin() + first, group.begin() + first + count);
          continue;
        }
        // A rare unbounded fit or pin exchange needs the complete board.
        // Restore this block, then execute it in input order.
        for (int j = count; j-- > 0;)
          if (installed[j]) {
            auto e = group[first + j];
            releaseAccess(e);
            NETS[e.first].terms[e.second].acc.swap(previous[j]);
          }
      }
      for (int j = 0; j < count; ++j) {
        auto e = group[first + j];
        if (!selectAccess(e) && !exchangeAccess(e, assigned))
          throw runtime_error("cannot reserve a legal M2 stub and M3 landing on " + NETS[e.first].name +
                              ", terminal " + to_string(e.second));
        assigned.push_back(e);
      }
    }
  cerr << "[pa] reserved DRC-fitted escapes on both layers for " << assigned.size() << " terminals\n";
}
