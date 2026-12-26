// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/io/board_input.hpp"
#include "brx/occupancy.hpp"
#include "brx/fixed_tips.hpp"
namespace brx::io {
void installTracks(const Design &d) {
  DIEX = d.height * KS;
  DIEY = d.width * KS;
  // Layers are independent until the cut grids, which read both adjacent
  // track sets. Errors surface in layer order, as in a serial loop.
  vector<exception_ptr> errors(NL);
#pragma omp parallel for schedule(dynamic, 1)
  for (int l = 0; l < NL; ++l) try {
    auto &v = TRK[l];
    auto &ly = LI[l];
    int limit = ly.vert ? DIEX : DIEY;
    for (auto &g : d.tracks)
      if (g.layer == ly.name && g.axis == (ly.vert ? "Y" : "X")) {
        for (long long i = 0; i < g.count; ++i) {
          long long t = (g.start + i * g.step) * KS;
          if (t >= limit)
            break;
          v.push_back(int(t));
        }
      }
    sort(v.begin(), v.end());
    v.erase(unique(v.begin(), v.end()), v.end());
    if (v.empty())
      throw runtime_error("missing preferred-direction TRACKS for " + string(ly.name));
    int step = INT_MAX;
    for (size_t j = 1; j < v.size(); ++j)
      step = min(step, v[j] - v[j - 1]);
    if (step < rule::pitch[l] * KS) {
      // DEF tracks tighter than the LEF pitch become the pitch when default
      // wires and every via landing still keep their spacing to a default
      // wire on the next track.
      int widest = rule::halfWidth[l];
      for (auto [cross, along] : {pair(rule::upperCross[l], rule::upperPad[l]),
                                  pair(l + 1 < NL ? rule::lowerCross[l + 1] : 0, l + 1 < NL ? rule::lowerPad[l + 1] : 0)})
        if (cross + rule::halfWidth[l] + rule::fixedSideSpacing(l, 2 * min(cross, along)) > step / KS) {
          widest = INT_MAX;
          break;
        }
      if (step % KS || widest == INT_MAX || 2 * rule::halfWidth[l] + rule::parallelSpacing[l] > step / KS)
        throw runtime_error("track grid tighter than the LEF pitch on " + string(ly.name));
      rule::pitch[l] = step / KS;
    }
    auto &blocks = firstTrackInBlock[l];
    blocks.resize((limit >> 8) + 1);
    size_t next = 0;
    for (size_t block = 0; block < blocks.size(); ++block) {
      while (next < v.size() && unsigned(v[next]) < (block << 8))
        ++next;
      blocks[block] = next;
    }
    TIX[l].assign(limit + 1, -1);
    for (size_t j = 0; j < v.size(); ++j)
      TIX[l][v[j]] = int(j);
    ly.t0 = v.front();
    ly.tn = int(v.size());
    ly.tp =
        v.size() > 1 ? int(lround(double(v.back() - v.front()) / (v.size() - 1))) : rule::pitch[l] * KS;
  } catch (...) {
    errors[l] = current_exception();
  }
  for (auto &e : errors)
    if (e)
      rethrow_exception(e);
  // Allocating the occupancy bins dominates on a large die.
#pragma omp parallel for schedule(dynamic, 1)
  for (int task = 0; task < 2 * NL; ++task) {
    int l = task / 2;
    if (task % 2)
      CUT[l].init(l);
    else
      OCC[l].init(l, LI[l].vert ? DIEY : DIEX);
  }
}
void preventCut(int k, const Shape &s, int dx, int dy) {
  auto &g = CUT[k];
  int lo = (LI[k].vert ? s.y1 - dy : s.x1 - dx) * KS, hi = (LI[k].vert ? s.y2 + dy : s.x2 + dx) * KS;
  int a = (LI[k].vert ? s.x1 - dx : s.y1 - dy) * KS, b = (LI[k].vert ? s.x2 + dx : s.y2 + dy) * KS;
  if (g.exclusions.empty())
    g.exclusions.resize(TRK[k].size());
  g.exclusionsSorted = false;
  g.exclusionBoxes.push_back({lo, hi, a, b});
  for (int t = trackCeil(k, lo); onTrack(k, t) && t <= hi; t = trackStep(k, t, 1))
    g.exclusions[trackIdx(k, t)].push_back({a, b});
}
// Same exclusions as preventCut on every element of a run. Elements on the
// same tracks whose along spans touch or overlap become one span: the
// union is unchanged, and mergeExclusions would join them anyway.
void preventCutRun(int k, const Shape &s, int count, Point step, int dx, int dy) {
  bool v = LI[k].vert;
  long long across = 1LL * (v ? step.y : step.x) * KS, along = 1LL * (v ? step.x : step.y) * KS;
  long long a = (v ? s.x1 - dx : s.y1 - dy) * KS, b = (v ? s.x2 + dx : s.y2 + dy) * KS;
  if (across || llabs(along) > b - a) {
    Shape e = s;
    for (int i = 0; i < count; ++i) {
      preventCut(k, e, dx, dy);
      e.x1 += step.x, e.x2 += step.x, e.y1 += step.y, e.y2 += step.y;
    }
    return;
  }
  long long shift = along * (count - 1);
  Shape whole = s;
  (v ? whole.x1 : whole.y1) += int(min(0LL, shift) / KS);
  (v ? whole.x2 : whole.y2) += int(max(0LL, shift) / KS);
  preventCut(k, whole, dx, dy);
}
namespace {
// Fixed cuts are not counted: keep pin cuts beyond the ADJACENTCUTS
// distance of them.
int fixedCutReach(int k) {
  int space = CI[k].s / KS;
  if (rule::countsAdjacentCuts(k))
    space = max(space, rule::adjacentWithin[k]);
  return CI[k].c / (2 * KS) + space;
}
} // namespace
void installFixedRun(const CutRun &run) {
  const auto &s = run.first;
  int k = cutLayer(s.layer);
  if (run.count == 1 || s.clearance || k < 0) {
    Shape e = s;
    for (int i = 0; i < run.count; ++i) {
      installFixed(e, -2, true);
      e.x1 += run.step.x, e.x2 += run.step.x, e.y1 += run.step.y, e.y2 += run.step.y;
    }
    return;
  }
  // The range checks of installFixed hold for every element when they
  // hold for both ends.
  Shape end = s;
  long long ex = 1LL * run.step.x * (run.count - 1), ey = 1LL * run.step.y * (run.count - 1);
  if (llabs(ex) > INT_MAX / (2 * KS) || llabs(ey) > INT_MAX / (2 * KS))
    throw runtime_error("fixed geometry outside routing coordinate range on " + s.layer);
  end.x1 += ex, end.x2 += ex, end.y1 += ey, end.y2 += ey;
  for (const auto &e : {s, end}) {
    if (min(e.x1, e.y1) < -INT_MAX / (2 * KS) || max(e.x2, e.y2) > INT_MAX / (2 * KS))
      throw runtime_error("fixed geometry outside routing coordinate range on " + e.layer);
    if (e.x1 > e.x2 || e.y1 > e.y2)
      throw runtime_error("inverted fixed rectangle on " + e.layer);
  }
  if (k >= NL)
    return;
  int reach = fixedCutReach(k);
  preventCutRun(k, s, run.count, run.step, reach, reach);
}
void prepareFixed(Shape s, int owner, bool conservative, vector<FixedRect> &out, int ownTrack) {
  if (s.clearance) {
    s.x1 -= s.clearance;
    s.y1 -= s.clearance;
    s.x2 += s.clearance;
    s.y2 += s.clearance;
    conservative = true;
  }
  // Keep signed eighth-nm arithmetic, including interval padding, in range.
  if (min(s.x1, s.y1) < -INT_MAX / (2 * KS) || max(s.x2, s.y2) > INT_MAX / (2 * KS))
    throw runtime_error("fixed geometry outside routing coordinate range on " + s.layer);
  if (s.x1 > s.x2 || s.y1 > s.y2)
    throw runtime_error("inverted fixed rectangle on " + s.layer);
  auto rect = [&](FixedRect::Kind kind, int layer, int dx = 0, int dy = 0) {
    FixedRect f{s.x1, s.y1, s.x2, s.y2, owner, kind, (signed char)layer, conservative};
    f.dx = dx, f.dy = dy, f.ownTrack = ownTrack;
    out.push_back(f);
  };
  if (int p = physicalLayer(s.layer); p >= 0 && rule::minimumCutWidth[p] &&
                                       min(s.x2 - s.x1, s.y2 - s.y1) >= rule::minimumCutWidth[p]) {
    // MINIMUMCUT: no single cut of the layer below or above on wide metal.
    if (p > 0)
      rect(FixedRect::Exclusion, p - 1, cutHalfX[p - 1], cutHalfY[p - 1]);
    if (p < NL)
      rect(FixedRect::Exclusion, p, cutHalfX[p], cutHalfY[p]);
  }
  if (physicalLayer(s.layer) == 0) {
    if (conservative)
      // Every new pin-layer via pad is enclosed in pre-existing pin metal.
      // Its metal adds no lateral spacing demand to the original pin layout.
      rect(FixedRect::Exclusion, 0, PIN.padHalf, rule::lowerPad[0]);
    return;
  }
  if (int k = cutLayer(s.layer); k >= 0) {
    if (k < NL)
      rect(FixedRect::Cut, k);
    return;
  }
  if (routingLayer(s.layer) >= 0)
    rect(FixedRect::Metal, routingLayer(s.layer));
}
namespace {
struct MetalReach {
  int c1, c2, a, b, reach, extra, tipReach;
};
MetalReach metalReach(const FixedRect &f) {
  int l = f.layer;
  bool h = LI[l].vert;
  int c1 = (h ? f.y1 : f.x1) * KS, c2 = (h ? f.y2 : f.x2) * KS, a = (h ? f.x1 : f.y1) * KS,
      b = (h ? f.x2 : f.y2) * KS;
  // Imported fixed PG and blockages can have wide, off-track polygons.
  // Include their corner/end and wide-metal spacing in the exclusion.
  // An owned default wire: a wire on a track closer than the spacing.
  // A cut landing wider than the wire on a track reaches farther across.
  int landing = max({LI[l].ext, rule::upperCross[l] * KS, l + 1 < NL ? rule::lowerCross[l + 1] * KS : 0,
                     l == 0 && !ALT.name.empty() ? ALT.upperCross * KS : 0});
  MetalReach m{c1, c2, a, b, max(3 * LI[l].w / 2, landing + rule::parallelSpacing[l] * KS), 0, INT_MIN};
  if (f.conservative) {
    // A layer with a wide-wire PRL spacing table keeps three widths
    // beside a wide polygon. isFree already supplies the longitudinal
    // EOL spacing, so add only the excess at either end.
    int sideGap = rule::fixedSideSpacing(l, min(c2 - c1, b - a) / KS) * KS;
    int endGap = LI[l].S;
    if (rule::wideTable[l]) {
      sideGap = max(sideGap, rule::corner[l] * KS);
      endGap = max(sideGap, LI[l].S);
    } else if (c2 - c1 != LI[l].w || !onTrack(l, c1 + LI[l].ext)) {
      sideGap = max(rule::corner[l], rule::parallelSpacing[l]) * KS;
    }
    m.reach = landing + sideGap;
    m.extra = max(0, endGap - LI[l].S);
    if (rule::minimumOverlap(l))
      m.tipReach = LI[l].ext + rule::pitch[l] * KS;
  } else if (f.ownTrack != INT_MIN && rule::corner[l]) {
    // An off-track lead (installed with its own track): a wire on a track
    // beyond its reach whose edge lies within the convex-corner spacing of
    // the lead's edge must not end within that spacing of the lead's tips.
    m.tipReach = LI[l].ext + rule::corner[l] * KS;
  }
  return m;
}
// Install one prepared rectangle on the routing tracks with index in
// [first, last). Fixed-end records go to `ends`.
void applyFixed(const FixedRect &f, int first, int last, unordered_map<int, FixedEnds> &ends) {
  if (f.kind == FixedRect::Exclusion) {
    preventCut(f.layer, {"", f.x1, f.y1, f.x2, f.y2}, f.dx, f.dy);
    return;
  }
  if (f.kind == FixedRect::Cut) {
    int k = f.layer, w = f.x2 - f.x1;
    if (!f.conservative && k == 0 && (w == 2 * cutHalfX[0] || w == 2 * cutHalfX[0] + 1) &&
        f.y2 - f.y1 == 2 * cutHalfY[0] && (f.y1 + f.y2) / 2 >= 0 && (f.x1 + f.x2) / 2 >= 0 &&
        (f.y1 + f.y2) / 2 <= DIEX / KS && (f.x1 + f.x2) / 2 <= DIEY / KS)
      CUT[0].add((f.y1 + f.y2) / 2 * KS, (f.x1 + f.x2) / 2 * KS, f.owner);
    else
      preventCut(k, {"", f.x1, f.y1, f.x2, f.y2}, fixedCutReach(k), fixedCutReach(k));
    return;
  }
  int l = f.layer;
  auto [c1, c2, a, b, reach, extra, tipReach] = metalReach(f);
  const auto &tracks = TRK[l];
  last = min(last, int(tracks.size()));
  if (tipReach != INT_MIN)
    for (int i = max(first, lowerTrackIndex(l, c1 - tipReach + 1)); i < last && tracks[i] < c2 + tipReach; ++i) {
      int t = tracks[i];
      if (t <= c1 - reach || t >= c2 + reach) {
        auto &e = ends[t];
        e.low.push_back(a);
        e.high.push_back(b);
      }
    }
  for (int i = max(first, lowerTrackIndex(l, c1 - reach + 1)); i < last && tracks[i] < c2 + reach; ++i) {
    int t = tracks[i];
    // Metal off this track (a conservative or an off-track lead's rectangle)
    // is an exclusion here: its corners are its fixed ends on the tracks
    // beyond.
    OCC[l].add(t, a - extra, b + extra, f.ownTrack == INT_MIN || t == f.ownTrack ? f.owner : -2,
               (!f.conservative && f.ownTrack == INT_MIN) || (c1 == t - LI[l].ext && c2 == t + LI[l].ext && !extra));
  }
}
} // namespace
void installFixed(Shape s, int owner, bool conservative, int ownTrack) {
  vector<FixedRect> rects;
  prepareFixed(move(s), owner, conservative, rects, ownTrack);
  for (const auto &f : rects) {
    if (f.kind == FixedRect::Metal && f.conservative)
      OCC[f.layer].overlappingFixed = true;
    applyFixed(f, 0, INT_MAX, fixedEnds[f.kind == FixedRect::Metal ? f.layer : 0]);
    // An off-track lead's tips: kept apart as lead tips, and every list it
    // added to (after sortFixedEnds) sorted again.
    if (f.kind != FixedRect::Metal || f.conservative || f.ownTrack == INT_MIN)
      continue;
    auto m = metalReach(f);
    if (m.tipReach == INT_MIN)
      continue;
    const int l = f.layer;
    const auto &tracks = TRK[l];
    for (int i = lowerTrackIndex(l, m.c1 - m.tipReach + 1); i < int(tracks.size()) && tracks[i] < m.c2 + m.tipReach;
         ++i) {
      int t = tracks[i];
      if (t > m.c1 - m.reach && t < m.c2 + m.reach)
        continue;
      auto &tips = leadTips[l][t];
      tips.low.push_back(m.a);
      tips.high.push_back(m.b);
      // No cut landing on this track may end within the corner spacing
      // before a tip (padFacesLeadTip): exclude those cut centres on the cut
      // layers below and above.
      const int gap = rule::corner[l] * KS;
      for (int k : {l, l + 1}) {
        if (k >= NL)
          continue;
        int pad = (k == l ? rule::upperPad[k] : rule::lowerPad[k]) * KS;
        for (auto [lo, hi] : {pair<int, int>{m.a - gap - pad + KS, m.a - pad}, {m.b + pad, m.b + gap + pad - KS}}) {
          // A layer with vert tracks runs along x (track = y).
          if (LI[l].vert)
            preventCut(k, {"", lo / KS, t / KS, hi / KS, t / KS}, 0, 0);
          else
            preventCut(k, {"", t / KS, lo / KS, t / KS, hi / KS}, 0, 0);
        }
      }
      for (auto *e : {&fixedEnds[l][t], &tips})
        for (auto list : {&e->low, &e->high}) {
          sort(list->begin(), list->end());
          list->erase(unique(list->begin(), list->end()), list->end());
        }
    }
  }
}
FixedSpan fixedSpan(const Shape &s, bool conservative) {
  int l = routingLayer(s.layer);
  if (l < 0)
    return {};
  FixedRect f{s.x1, s.y1, s.x2, s.y2, -2, FixedRect::Metal, (signed char)l, conservative};
  auto m = metalReach(f);
  return {l, m.c1, m.c2, m.a, m.b, m.reach, m.extra};
}
void installFixedBatch(const vector<vector<FixedRect>> &chunks, const vector<CutRun> &runs) {
  // Each cut grid takes its rectangles in order. Metal splits further by
  // track: an interval touches only the bins of its own track. Every track
  // thus sees the serial sequence of insertions.
  constexpr int pieces = 32;
  auto isCut = [](const string &layer) {
    int k = cutLayer(layer);
    return k >= 0 && k < NL;
  };
  struct Partition {
    vector<vector<const FixedRect *>> jobs = vector<vector<const FixedRect *>>(NL * (pieces + 1));
    vector<char> conservative = vector<char>(NL);
    vector<vector<const CutRun *>> runs = vector<vector<const CutRun *>>(NL);
  };
  const size_t count = min<size_t>(omp_get_max_threads(), max<size_t>(chunks.size(), 1));
  vector<Partition> parts(count);
  auto pieceStart = [](int l, int piece) { return int(1LL * TRK[l].size() * piece / pieces); };
#pragma omp parallel for schedule(static) if (count > 1)
  for (size_t i = 0; i < count; ++i) {
    auto &part = parts[i];
    for (size_t c = chunks.size() * i / count; c < chunks.size() * (i + 1) / count; ++c)
      for (const auto &f : chunks[c]) {
        if (f.kind != FixedRect::Metal) {
          part.jobs[f.layer].push_back(&f);
          continue;
        }
        if (f.conservative)
          part.conservative[f.layer] = true;
        if (f.first >= f.last)
          continue;
        size_t tracks = TRK[f.layer].size();
        int piece = ((size_t(f.first) + 1) * pieces - 1) / tracks;
        for (; piece < pieces && pieceStart(f.layer, piece) < f.last; ++piece)
          part.jobs[NL + f.layer * pieces + piece].push_back(&f);
      }
    for (size_t j = runs.size() * i / count; j < runs.size() * (i + 1) / count; ++j)
      if (isCut(runs[j].first.layer))
        part.runs[cutLayer(runs[j].first.layer)].push_back(&runs[j]);
  }
  for (const auto &part : parts)
    for (int l = 0; l < NL; ++l)
      OCC[l].overlappingFixed |= bool(part.conservative[l]);
  vector<unordered_map<int, FixedEnds>> ends(NL * pieces);
  vector<exception_ptr> errors(NL);
#pragma omp parallel for schedule(dynamic, 1)
  for (int task = 0; task < NL * (pieces + 1); ++task) {
    if (task < NL) {
      int k = task;
      unordered_map<int, FixedEnds> none;
      for (const auto &part : parts)
        for (auto *f : part.jobs[k])
          applyFixed(*f, 0, INT_MAX, none);
      try {
        for (const auto &part : parts)
          for (auto *run : part.runs[k])
            installFixedRun(*run);
      } catch (...) {
        errors[k] = current_exception();
      }
      continue;
    }
    int l = (task - NL) / pieces, piece = (task - NL) % pieces;
    for (const auto &part : parts)
      for (auto *f : part.jobs[task])
        applyFixed(*f, pieceStart(l, piece), pieceStart(l, piece + 1), ends[l * pieces + piece]);
  }
  for (auto &e : errors)
    if (e)
      rethrow_exception(e);
  for (int l = 0; l < NL; ++l)
    for (int piece = 0; piece < pieces; ++piece)
      for (auto &[track, e] : ends[l * pieces + piece]) {
        auto &to = fixedEnds[l][track];
        to.low.insert(to.low.end(), e.low.begin(), e.low.end());
        to.high.insert(to.high.end(), e.high.begin(), e.high.end());
      }
  for (const auto &run : runs)
    if (!isCut(run.first.layer))
      installFixedRun(run);
}
void trackRange(FixedRect &f) {
  if (f.kind != FixedRect::Metal)
    return;
  auto m = metalReach(f);
  int l = f.layer, reach = max(m.reach, m.tipReach == INT_MIN ? 0 : m.tipReach);
  f.first = lowerTrackIndex(l, m.c1 - reach + 1);
  f.last = lowerTrackIndex(l, m.c2 + reach);
}
bool approachDead(int l, int q, int along, int pad, const vector<int> &low, const vector<int> &high) {
  return padFacesLeadTip(l, q, along - pad, along + pad, low, high);
}
// Reserve a crossing off the private macro lead. A minimum-area M5
// landing can fit between two M6 tracks without reaching either one.
bool reserveMacroExit(int id, Term &term, Via arrival) {
  int l = term.ioL, at = term.ioa, track = term.iot;
  for (int next : {l - 1, l + 1}) {
    if (next < 0 || next >= NL)
      continue;
    vector<int> targets;
    for (int q = trackCeil(next, at - 4 * LI[next].tp); onTrack(next, q) && q <= at + 4 * LI[next].tp;
         q = trackStep(next, q, 1))
      targets.push_back(q);
    stable_sort(targets.begin(), targets.end(), [&](int a, int b) { return abs(a - at) < abs(b - at); });
    for (int q : targets) {
      int k = max(l, next);
      int x = LI[l].vert ? track : q, y = LI[l].vert ? q : track;
      if ((arrival.k == k &&
           (arrival.x == x && arrival.y == y || CUT[k].conflict1({arrival.x, arrival.y, id}, x, y))) ||
          CUT[k].check(x, y, id) != 0)
        continue;
      // The cut's landing on the next layer must not face a lead tip.
      if (approachDead(next, q, track, (next < l ? rule::lowerPad[k] : rule::upperPad[k]) * KS))
        continue;
      int lo = min(at, q) - LI[l].pad, hi = max(at, q) + LI[l].pad;
      int half = max(LI[next].pad, rule::minLength[next] * KS / 2);
      if (!OCC[l].isFree(track, lo, hi, id) || !OCC[next].isFree(q, track - half, track + half, id))
        continue;
      OCC[l].add(track, lo, hi, id);
      OCC[next].add(q, track - half, track + half, id);
      CUT[k].add(x, y, id, true);
      term.resv.push_back({l, track, lo, hi});
      term.resv.push_back({next, q, track - half, track + half});
      term.macroExit = {k, x, y};
      return true;
    }
  }
  return false;
}
void toggleMacroClaims(bool install) {
  for (int id = 0; id < int(NETS.size()); ++id)
    for (const auto &t : NETS[id].terms) {
      auto [k, x, y] = t.macroExit;
      if (k < 0)
        continue;
      for (auto [l, tr, lo, hi] : t.resv) {
        if (install)
          OCC[l].add(tr, lo, hi, id);
        else
          OCC[l].del(tr, lo, hi, id);
      }
      if (install)
        CUT[k].add(x, y, id, true);
      else
        CUT[k].del(x, y, id, true);
    }
}
// Whether another net's metal overlaps any interval a claimed exit holds:
// its crossing and landing reservations and the wide landings of its
// provisional cut. Read from the occupancy itself, not from a claim record.
bool macroExitOverlapped(int id, const Term &t) {
  auto [k, x, y] = t.macroExit;
  if (k < 0)
    return false;
  vector<Iv> hits;
  // conflicts() widens by the layer spacing: narrow by it for plain overlap.
  auto covered = [&](int l, int tr, int lo, int hi) {
    hits.clear();
    OCC[l].conflicts(tr, lo + LI[l].S, hi - LI[l].S, id, hits);
    return !hits.empty();
  };
  for (auto [l, tr, lo, hi] : t.resv)
    if (covered(l, tr, lo, hi))
      return true;
  bool any = false;
  wideLandingTracks(k, x, y, [&](int l, int tr, int lo, int hi) {
    any = covered(l, tr, lo, hi);
    return !any;
  });
  return any;
}
void releaseMacroExit(int id, Term &t) {
  auto [k, x, y] = t.macroExit;
  if (k < 0)
    return;
  for (auto [l, tr, lo, hi] : t.resv)
    OCC[l].del(tr, lo, hi, id);
  CUT[k].del(x, y, id, true);
  t.resv.clear();
  t.macroExit = {-1, 0, 0};
}
// Claimed macro exits that other nets' metal overlaps. connectMacroPorts
// keeps this at zero.
int overlappedMacroExits() {
  int bad = 0;
  for (int id = 0; id < int(NETS.size()); ++id)
    for (const auto &t : NETS[id].terms)
      bad += macroExitOverlapped(id, t);
  return bad;
}
void reservePorts() {
  constexpr int reach = 3000;
  for (size_t i = 0; i < NETS.size(); ++i)
    for (auto &t : NETS[i].terms)
      if (t.privateLead)
        continue; // after pin access: reserveLeadExits
      else if (t.macroPort) {
        if (t.macroExit[0] < 0)
          reserveMacroExit(i, t, {-1, 0, 0});
      } else if (t.ioL >= 0) {
        int l = t.ioL, a = t.ioa, p = LI[l].pad;
        bool lower = a < (LI[l].vert ? DIEY : DIEX) / 2;
        int lo = a - p - (lower ? 0 : reach), hi = a + p + (lower ? reach : 0);
        // The reservation reaches a track of an adjacent layer inward, where
        // the port can leave through a cut.
        for (int k : {l - 1, l + 1})
          if (k >= 0 && k < NL) {
            int c = lower ? trackCeil(k, a) : trackFloor(k, a);
            if (onTrack(k, c) && lower)
              hi = max(hi, c + p);
            else if (onTrack(k, c))
              lo = min(lo, c - p);
          }
        if (OCC[l].isFree(t.iot, lo, hi, i))
          OCC[l].add(t.iot, lo, hi, i);
      }
}
// A private off-track lead is short and ends on layer 1; once pin access
// has claimed its escapes, keep one crossing off each lead free so later
// wires cannot box it in. Its top cut sits at the anchor.
void reserveLeadExits() {
  for (size_t i = 0; i < NETS.size(); ++i)
    for (auto &t : NETS[i].terms)
      if (t.privateLead && t.macroExit[0] < 0) {
        int l = t.ioL;
        reserveMacroExit(i, t, {l, LI[l].vert ? t.iot : t.ioa, LI[l].vert ? t.ioa : t.iot});
      }
}
} // namespace brx::io
