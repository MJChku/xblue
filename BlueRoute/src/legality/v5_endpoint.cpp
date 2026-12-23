// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/physical.hpp"
#include "brx/window_rules.hpp"
#include "brx/closure_region.hpp"

namespace brx {
namespace {
constexpr int m6 = 4;
pair<int, int> upperSpan(Via cut) {
  int half = cut.k == m6 ? asap7::upperPadNm[m6] : asap7::lowerPadNm[m6 + 1];
  int x = cut.y / KS;
  if (cut.form == ViaForm::leftM6)
    return {x - 12, x + 34};
  if (cut.form == ViaForm::rightM6)
    return {x - 34, x + 12};
  return {x - half, x + half};
}
// The cut has to touch the vertical edge of the merged M6 polygon. Check
// every other contact under that polygon before moving its endpoint.
enum class EndResult {
  fitted,
  dieEdge,
  sharedWire,
  contact,
  lead,
  pin,
  occupied,
  corner,
  worker,
  disconnected,
  noRun
};
constexpr const char *endNames[] = {"fitted",   "die",    "shared-wire", "cut",          "lead",  "pin",
                                    "occupied", "corner", "worker",      "connectivity", "no-run"};
// A flush fit changes just one M6 wire and the top plate of its cut.
// Once the net has passed the emitted-geometry connectivity check, keep
// its certificate when every old contact still meets the fitted wire.
bool retainsContacts(const Net &net, const Seg &before, const Seg &run, Via oldCut, int cutIndex) {
  if (!net.leads.empty() || !net.accessLandings.empty() || before.a == before.b || run.a == run.b ||
      before.a % KS || before.b % KS || before.t % KS)
    return false;
  const int pad = LI[m6].pad / KS;
  int oldLo = before.a / KS - pad, oldHi = before.b / KS + pad, lo = run.a / KS - pad, hi = run.b / KS + pad;
  auto enclosed = [](pair<int, int> plate, int low, int high) {
    return low <= plate.first && plate.second <= high;
  };
  if (!enclosed(upperSpan(oldCut), oldLo, oldHi) || !enclosed(upperSpan(net.vias[cutIndex]), lo, hi))
    return false;
  // Avoid any run that could merge with the emitted polygon, or touch it
  // across tracks. Its effective endpoints would require the full union.
  for (const auto &s : net.segs)
    if (&s != &run && s.L == m6 && abs(s.t / KS - run.t / KS) <= 2 * asap7::halfWidthNm[m6] &&
        s.a - LI[m6].pad < max(hi, oldHi) * KS + LI[m6].S &&
        s.b + LI[m6].pad > min(lo, oldLo) * KS - LI[m6].S)
      return false;
  for (const auto *cuts : {&net.vias, &net.leadCuts})
    for (const auto &v : *cuts) {
      if (&v == &net.vias[cutIndex] || (v.k != m6 && v.k != m6 + 1) ||
          abs(v.x / KS - run.t / KS) > 2 * asap7::halfWidthNm[m6])
        continue;
      auto [a, b] = upperSpan(v);
      if (a <= oldHi && b >= oldLo && (a > hi || b < lo))
        return false;
    }
  // fitEnd checked every touching M6 terminal rectangle before this call.
  return true;
}
EndResult fitEnd(int id, Net &net, int cutIndex, Seg &run, bool left, const Patch &neighbors, bool &joined) {
  auto &cut = net.vias[cutIndex];
  const int x = cut.y / KS, row = run.t / KS, pad = LI[m6].pad / KS;
  int lo = (run.a - LI[m6].pad) / KS, hi = (run.b + LI[m6].pad) / KS;
  if (left) {
    lo = x - 12;
    hi = max(hi, lo + asap7::minLengthNm[m6]);
  } else {
    hi = x + 12;
    lo = min(lo, hi - asap7::minLengthNm[m6]);
  }
  if (lo < 0 || hi > DIEY / KS)
    return EndResult::dieEdge;
  for (const auto *cuts : {&net.vias, &net.leadCuts})
    for (const auto &v : *cuts) {
      if (&v == &cut || (v.k != 4 && v.k != 5) || v.x != run.t || v.y < run.a - LI[m6].pad ||
          v.y > run.b + LI[m6].pad)
        continue;
      // The deck evaluates both opposite vertical ends of a single M6
      // polygon together. Two individually flush V5s at opposite ends
      // yield two enclosure markers. Share the wire with V6, not a second V5.
      if (v.k == m6 && v.form != ViaForm::standard)
        return EndResult::sharedWire;
      auto [a, b] = upperSpan(v);
      if (left ? a < lo : b > hi)
        return EndResult::contact;
    }
  for (auto lead : net.leads) {
    if (lead.L != m6 || lead.t != run.t)
      continue;
    int a = (lead.a - LI[m6].ext) / KS, b = (lead.b + LI[m6].ext) / KS;
    if (b >= (run.a - LI[m6].pad) / KS && a <= (run.b + LI[m6].pad) / KS && (left ? a < lo : b > hi))
      return EndResult::lead;
  }
  for (auto p : pinGeometry[id]) {
    auto r = p.rect;
    if (r.layer != m6 + 1 || r.y1 > row + 16 || r.y2 < row - 16)
      continue;
    if (r.x2 >= (run.a - LI[m6].pad) / KS && r.x1 <= (run.b + LI[m6].pad) / KS &&
        (left ? r.x1 < lo : r.x2 > hi))
      return EndResult::pin;
  }
  static const Patch empty;
  View board{neighbors, empty};
  for (auto iv : nearby(board, m6, run.t, lo * KS - LI[m6].S + 1, hi * KS + LI[m6].S - 1))
    if (iv.net != id && iv.net != fixedOwner(id) && !isHalo(iv.net))
      return EndResult::occupied;
  for (int sign : {-1, 1}) {
    int tr = run.t + sign * asap7::pitchNm[m6] * KS;
    for (auto iv : nearby(board, m6, tr, (lo - 80) * KS, (hi + 80) * KS)) {
      if (!iv.physical || isHalo(iv.net))
        continue;
      if (asap7::facingEnds(lo * KS - iv.hi, m6) || asap7::facingEnds(iv.lo - hi * KS, m6))
        return EndResult::corner;
    }
  }
  Seg before = run;
  Via oldCut = cut;
  run.a = (lo + pad) * KS;
  run.b = (hi - pad) * KS;
  cut.form = left ? ViaForm::leftM6 : ViaForm::rightM6;
  bool windowSafe = true;
  int pitch = asap7::pitchNm[m6];
  if (boundarySide(row, 16, 27, true) || boundarySide(x, 12, 34, false) ||
      boundarySide(row - pitch, 16, 27, true) == 1 || boundarySide(row + pitch, 16, 27, true) == -1) {
    Patch proposed;
    proposed[id].runs = net.segs;
    proposed[id].cuts = net.vias;
    View view{neighbors, proposed};
    windowSafe = addedWindowErrors(id, proposed.at(id), view).empty();
  }
  if (!windowSafe || !supportsPrivateLandings(net, net.segs) ||
      (!(joined && retainsContacts(net, before, run, oldCut, cutIndex)) && !terminalsJoined(id, net))) {
    run = before;
    cut.form = ViaForm::standard;
    if (oldCut.form != ViaForm::standard)
      joined = false;
    return windowSafe ? EndResult::disconnected : EndResult::worker;
  }
  joined = true;
  return EndResult::fitted;
}
bool fitLanding(int id, Net &n, int i, const Patch &neighbors, bool &joined, EndResult *reason = nullptr) {
  if (reason)
    *reason = EndResult::noRun;
  const Via c = n.vias[i];
  for (auto &s : n.segs) {
    if (s.L != m6 || s.t != c.x || c.y < s.a - LI[m6].pad || c.y > s.b + LI[m6].pad)
      continue;
    bool left = c.y - s.a <= s.b - c.y;
    auto first = fitEnd(id, n, i, s, left, neighbors, joined);
    if (first != EndResult::fitted && fitEnd(id, n, i, s, !left, neighbors, joined) != EndResult::fitted) {
      if (reason)
        *reason = first;
      return false;
    }
    return true;
  }
  return false;
}
// Test the actual, merged M6 shape. A route may fit the default via yet
// leave a facing end or an exposed pad after its asymmetric landing is used.
Net finalNet(int id, const Tree &t) {
  Net n = NETS[id];
  n.segs = t.runs;
  n.vias = t.cuts;
  // Macro access cuts retain their immutable coordinates. Their actual M6
  // end geometry participates in the very same fit as a routed V5.
  n.leadCuts.erase(remove_if(n.leadCuts.begin(), n.leadCuts.end(),
                             [&](Via c) {
                               if (c.k != m6)
                                 return false;
                               n.vias.push_back(c);
                               return true;
                             }),
                   n.leadCuts.end());
  for (int i = 0; i < int(n.terms.size()); ++i)
    if (n.terms[i].chosen >= 0 && n.terms[i].ioL < 0)
      n.terms[i].acc[n.terms[i].chosen] = t.pins[i];
  return n;
}
} // namespace
vector<Via> blockedLandings(int id, const Tree &t, const Patch &neighbors) {
  Net n = finalNet(id, t);
  vector<Via> blocked;
  bool joined = false;
  for (int i = 0; i < int(n.vias.size()); ++i)
    if (n.vias[i].k == m6 && !fitLanding(id, n, i, neighbors, joined))
      blocked.push_back(n.vias[i]);
  return blocked;
}
void fitV5Ends() {
  int fitted = 0, remaining = 0;
  map<EndResult, int> reasons;
  auto hasV5 = [](int id) {
    auto v5 = [](Via c) { return c.k == m6; };
    return any_of(layouts[id].cuts.begin(), layouts[id].cuts.end(), v5) ||
           any_of(NETS[id].leadCuts.begin(), NETS[id].leadCuts.end(), v5);
  };
  ClosureChanges changes;
  constexpr int batch = 128;
  for (int first = 0; first < int(layouts.size());) {
    vector<int> ids;
    int end = first;
    while (end < int(layouts.size()) && ids.size() < batch) {
      if (hasV5(end))
        ids.push_back(end);
      ++end;
    }
    int size = ids.size();
    struct Fit {
      Net net;
      vector<Via> blocked;
      int count = 0;
    };
    auto fit = [&](int id) {
      Fit f{finalNet(id, layouts[id])};
      bool joined = false;
      for (int i = 0; i < int(f.net.vias.size()); ++i)
        if (f.net.vias[i].k == m6) {
          if (fitLanding(id, f.net, i, {}, joined))
            ++f.count;
          else
            f.blocked.push_back(f.net.vias[i]);
        }
      return f;
    };
    vector<Fit> proposals(size);
    vector<unsigned> revision(size);
    unsigned snapshot = changes.generation;
#pragma omp parallel for schedule(dynamic, 1) if (size >= 8)
    for (int j = 0; j < size; ++j) {
      int id = ids[j];
      revision[j] = versions[id];
      proposals[j] = fit(id);
    }
    int sampled = 0;
    for (int id = first; id < end; ++id) {
      bool cached = sampled < size && ids[sampled] == id;
      // An earlier blocked-landing repair can introduce the first V5 on a
      // later net. Visit it in net order even if the snapshot had none.
      if (!cached && (snapshot == changes.generation || !hasV5(id)))
        continue;
      const auto &tree = layouts[id];
      auto &privateCuts = NETS[id].leadCuts;
      Fit fresh;
      Fit &f = cached ? proposals[sampled] : fresh;
      if (!cached || versions[id] != revision[sampled] ||
          (snapshot != changes.generation && changes.stale(ClosureBox(id, tree), snapshot)))
        f = fit(id);
      if (cached)
        ++sampled;
      auto &[n, blocked, count] = f;
      if (!blocked.empty()) {
        shiftBlockedLandings(id, move(blocked));
        n = finalNet(id, tree);
        count = 0;
        bool joined = false;
        for (int i = 0; i < int(n.vias.size()); ++i)
          if (n.vias[i].k == m6) {
            EndResult reason;
            if (fitLanding(id, n, i, {}, joined, &reason))
              ++count;
            else {
              ++remaining;
              if (++reasons[reason] == 1)
                cerr << "[V5 example] " << endNames[static_cast<int>(reason)] << " " << n.name << " at "
                     << n.vias[i].y / KS << " " << n.vias[i].x / KS << "\n";
            }
          }
      }
      fitted += count;
      if (count) {
        size_t j = tree.cuts.size();
        for (auto &v : privateCuts)
          if (v.k == m6)
            v.form = n.vias.at(j++).form;
        n.vias.resize(tree.cuts.size());
        Tree complete{move(n.segs), move(n.vias), tree.pins};
        publish({{id, move(complete)}});
      }
    }
    first = end;
  }
  for (auto [reason, count] : reasons)
    cerr << "[V5 obstacle] " << endNames[static_cast<int>(reason)] << " " << count << "\n";
  if (fitted || remaining)
    cerr << "[V5] flush M6 landings " << fitted << " remaining default " << remaining << "\n";
}
} // namespace brx
