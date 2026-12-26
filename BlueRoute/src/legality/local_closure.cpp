// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/window_rules.hpp"
#include "brx/closure_region.hpp"
#include "brx/moves.hpp"

namespace brx {
namespace {
bool touchesCut(Seg s, Via v) {
  return (v.k == s.L || v.k - 1 == s.L) && cross(s.L, v) == s.t && contains(s, along(s.L, v));
}
} // namespace
// Slide the short M2 connection of a terminal while keeping its M3 trunk.
// Restrict this edit to one pin and its one upward cut on that stub.
bool shiftAccess(Tree &t, int u, Cand b) {
  Cand a = t.pins[u];
  if (same(a, b) || a.via || b.via)
    return false;
  Via pin{0, a.x, a.y};
  auto it = find_if(t.runs.begin(), t.runs.end(), [&](Seg s) { return s.L == 0 && touchesCut(s, pin); });
  if (it == t.runs.end())
    return false;
  int down = -1, up = -1;
  for (int j = 0; j < int(t.cuts.size()); ++j)
    if (touchesCut(*it, t.cuts[j])) {
      if (t.cuts[j].k == 1 && up < 0)
        up = j;
      else if (key(t.cuts[j]) == key(pin) && down < 0)
        down = j;
      else
        return false;
    }
  if (up < 0 || down < 0)
    return false;
  auto v = t.cuts[up];
  auto trunk = find_if(t.runs.begin(), t.runs.end(), [&](Seg s) { return s.L == 1 && touchesCut(s, v); });
  if (trunk == t.runs.end())
    return false;
  t.cuts[up].x = b.x;
  t.cuts[down] = {0, b.x, b.y};
  t.pins[u] = b;
  *it = {0, b.x, min(b.y, v.y), max(b.y, v.y)};
  trunk->a = min(trunk->a, b.x);
  trunk->b = max(trunk->b, b.x);
  return true;
}
namespace {

bool repair(int id, Witness w) {
  const auto &original = layouts[id];
  // A valid fixed pin may connect disjoint run intervals on its own net.
  // A pure extension preserves that connection without rebuilding its topology.
  for (int i = 0; i < int(original.runs.size()); ++i) {
    Seg s = original.runs[i];
    if (s.L != w.layer || abs(s.t / KS - w.track) > rule::pitch[s.L] ||
        w.along * KS < s.a - 2 * LI[s.L].S || w.along * KS > s.b + 2 * LI[s.L].S)
      continue;
    Patch p{{id, original}};
    if (!fitExtension(id, i, p))
      continue;
    static const Patch empty;
    View v{empty, p};
    if (physicalErrors(id, p.at(id), v).count(w) || windowErrors(id, p.at(id), v).count(w))
      continue;
    publish(p);
    return true;
  }
  if (closureMoves(id, w, [&](const Tree &t, const View &view) {
        return !windowErrors(id, t, view).count(w) && !physicalErrors(id, t, view).count(w);
      }))
    return true;
  return packEndWindow(id, w) || moveFacingEnd(id, w) || shoveForClearance(id, w) || moveBridge(id, w) ||
         shoveForClearance(id, w, false) || shoveEnds(id, w) || jogWitness(id, w) || reconnectPair(id, w) ||
         reconnectEnd(id, w) || reconnectPinAtEnd(id, w) || shoveContact(id, w) ||
         moveContactToRun(id, w) || clearFixedFacing(id, w);
}
} // namespace
// The topology-keeping local moves of closure around witness w: each edit
// is legalized and kept only if resolved() accepts it.
bool closureMoves(int id, Witness w, const function<bool(const Tree &, const View &)> &resolved) {
  const auto &original = layouts[id];
  auto tryEdit = [&](Tree tree) {
    Patch p{{id, tree}};
    if (!legalize({}, p, true)) {
      p.at(id) = move(tree);
      if (!legalLocalEdit(id, p))
        return false;
    }
    static const Patch empty;
    View view{empty, p};
    if (!resolved(p.at(id), view))
      return false;
    publish(p);
    return true;
  };
  if (tryEdit(original))
    return true;
  Via pos = crossing(0, w.layer, w.track * KS, w.along * KS);
  int radius = 4 * rule::pitch[w.layer] * KS;
  // Remove a local redundant cut only when the physical terminal union stays
  // connected. A via that lands on a dead-end patch has no electrical load.
  for (int k = 0; k < int(original.cuts.size()); ++k) {
    Via c = original.cuts[k];
    if (!c.k || (c.k != w.layer && c.k != w.layer + 1) || abs(c.x - pos.x) + abs(c.y - pos.y) > radius)
      continue;
    Tree t = original;
    t.cuts.erase(t.cuts.begin() + k);
    t.runs.erase(remove_if(t.runs.begin(), t.runs.end(),
                           [&](Seg s) {
                             if (!touchesCut(s, c))
                               return false;
                             for (const auto &term : NETS[id].terms)
                               if (term.ioL == s.L && term.iot == s.t && contains(s, term.ioa))
                                 return false;
                             return none_of(t.cuts.begin(), t.cuts.end(),
                                            [&](Via v) { return touchesCut(s, v); });
                           }),
                 t.runs.end());
    if (tryEdit(move(t)))
      return true;
  }
  for (size_t u = 0; u < original.pins.size(); ++u) {
    auto a = original.pins[u];
    auto &term = NETS[id].terms[u];
    if (term.ioL >= 0 || abs(a.x - pos.x) + abs(a.y - pos.y) > radius)
      continue;
    for (auto b : term.refineAccess) {
      Tree t = original;
      if (shiftAccess(t, u, b) && tryEdit(move(t)))
        return true;
    }
  }
  // Relocate the perpendicular that determines a bad via's along-track
  // coordinate, or shift the trunk itself. All other branches retain topology.
  for (int i = 0; i < int(original.runs.size()); ++i) {
    Seg s = original.runs[i];
    if (abs(s.L - w.layer) > 1 || abs(s.t - cross(s.L, pos)) > radius || along(s.L, pos) < s.a - radius ||
        along(s.L, pos) > s.b + radius)
      continue;
    for (int dist = 1; dist <= 8; ++dist)
      for (int dir : {-1, 1}) {
        int tr = trackStep(s.L, s.t, dir * dist);
        if (!onTrack(s.L, tr))
          continue;
        Tree t = original;
        if (shiftRun(t, id, i, tr) && tryEdit(move(t)))
          return true;
      }
  }
  for (size_t u = 0; u < original.pins.size(); ++u) {
    auto a = original.pins[u];
    auto &term = NETS[id].terms[u];
    if (term.ioL >= 0 || abs(a.x - pos.x) + abs(a.y - pos.y) > radius)
      continue;
    Tree trimmed = original;
    if (!detachPin(trimmed, id, u))
      continue;
    for (auto b : term.refineAccess) {
      Tree t = trimmed;
      if (attachPin(t, id, u, b) && tryEdit(move(t)))
        return true;
    }
  }
  for (int k = 0; k < int(original.cuts.size()); ++k) {
    auto c = original.cuts[k];
    if (!c.k || (c.k != w.layer && c.k != w.layer + 1) || abs(c.x - pos.x) + abs(c.y - pos.y) > radius)
      continue;
    for (int l : {w.layer, c.k == w.layer ? c.k - 1 : c.k})
      for (int a : {-1, 1, -2, 2, -3, 3, -4, 4})
        for (int b : {-1, 1, -2, 2, -3, 3, -4, 4}) {
          Tree t = original;
          if (jogCut(t, k, l, a, b) && tryEdit(move(t)))
            return true;
        }
  }
  return false;
}
void closeWindows(bool (*repairWitness)(int, Witness)) {
  struct United {
    United() { unitedCorners = true; }
    ~United() { unitedCorners = false; }
  } united;
  static const Patch empty;
  View view{empty, empty};
  ClosureChanges changes;
  struct Observation {
    set<Witness> errors;
    ClosureBox box;
    unsigned generation = 0, version = UINT_MAX;
  };
  vector<Observation> cache(layouts.size());
  auto stale = [&](int id) {
    const auto &o = cache[id];
    return o.version != versions[id] || changes.stale(o.box, o.generation);
  };
  auto inspect = [&](int id) {
    auto &o = cache[id];
    if (o.version != versions[id])
      o.box = ClosureBox(id, layouts[id]);
    o.version = versions[id];
    o.generation = changes.generation;
    o.errors = windowErrors(id, layouts[id], view);
    o.errors.merge(physicalErrors(id, layouts[id], view));
  };
  // A repair can leave a new witness on its own or a neighbouring net, and
  // two repairs can undo each other. The witnesses a sweep finds (resolved
  // plus remaining) must be strictly fewer than the sweep before found, so
  // closure takes at most as many sweeps as it first finds witnesses.
  size_t last = SIZE_MAX;
  for (int pass = 0;; ++pass) {
    int fixed = 0, remaining = 0;
    constexpr int batch = 4096;
    for (int first = 0; first < int(layouts.size()); first += batch) {
      int end = min(first + batch, int(layouts.size()));
      unsigned snapshot = changes.generation;
#pragma omp parallel for schedule(dynamic, 32) if (end - first >= 256)
      for (int id = first; id < end; ++id) {
        if (!pass || stale(id))
          inspect(id);
        else
          cache[id].generation = snapshot;
      }
      for (int id = first; id < end; ++id) {
        if (changes.generation != snapshot && stale(id))
          inspect(id);
        for (auto w : cache[id].errors) {
          if (!windowErrors(id, layouts[id], view).count(w) &&
              !physicalErrors(id, layouts[id], view).count(w))
            continue;
          if (repairWitness ? repairWitness(id, w) : repair(id, w))
            ++fixed;
          else
            ++remaining;
        }
      }
    }
    cerr << "[local closure] sweep " << pass << " resolved " << fixed << " remaining " << remaining << "\n";
    const size_t seen = size_t(fixed) + remaining;
    const bool stalled = fixed && seen >= last;
    last = seen;
    if (stalled) {
      // No progress: count what is left on the actual layouts.
      remaining = 0;
      for (int id = 0; id < int(layouts.size()); ++id)
        remaining += windowErrors(id, layouts[id], view).size() + physicalErrors(id, layouts[id], view).size();
      cerr << "[local closure] sweep " << pass << " found " << seen << " witnesses, not fewer than the sweep"
           << " before: no progress, " << remaining << " left\n";
    }
    if (!fixed || stalled) {
      if (remaining)
        for (int id = 0; id < int(layouts.size()); ++id) {
          auto log = [&](const char *type, const set<Witness> &errors) {
            for (auto w : errors) {
              cerr << "[blocked] " << NETS[id].name << " " << type << " M" << w.layer + 2 << " track "
                   << w.track << " along " << w.along << " neighbor " << w.neighbor << "\n";
              describeWitness(id, w, view);
            }
          };
          log("worker", windowErrors(id, layouts[id], view));
          log("geometry", physicalErrors(id, layouts[id], view));
        }
      if (remaining)
        throw runtime_error(string(stalled ? "local closure made no progress; " : "") +
                            "unresolved local design-rule witnesses: " + to_string(remaining));
      return;
    }
  }
}
} // namespace brx
