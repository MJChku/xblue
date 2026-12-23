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
  array<exception_ptr, NL> errors;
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
    for (size_t j = 1; j < v.size(); ++j)
      if (v[j] - v[j - 1] < asap7::pitchNm[l] * KS)
        throw runtime_error("track grid tighter than calibrated pitch on " + string(ly.name));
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
        v.size() > 1 ? int(lround(double(v.back() - v.front()) / (v.size() - 1))) : asap7::pitchNm[l] * KS;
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
void installFixedRun(const CutRun &run) {
  const auto &s = run.first;
  int k = s.layer.size() == 2 && s.layer[0] == 'V' ? s.layer[1] - '1' : -1;
  if (run.count == 1 || s.clearance || k < 0 || k > 8) {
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
  int reach = CI[k].c / (2 * KS) + CI[k].s / KS;
  preventCutRun(k, s, run.count, run.step, reach, reach);
}
bool prepareFixed(Shape s, int owner, bool conservative, FixedRect &out) {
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
  out = {s.x1, s.y1, s.x2, s.y2, owner, FixedRect::Pad, 0, conservative};
  if (s.layer == "M1")
    // Every new M1 via pad is enclosed in pre-existing pin metal.
    // Its metal adds no lateral spacing demand to the original M1 layout.
    return conservative;
  if (s.layer.size() != 2 || s.layer[1] < '1' || s.layer[1] > '7')
    return false;
  if (s.layer[0] == 'V') {
    out.kind = FixedRect::Cut;
    out.layer = s.layer[1] - '1';
    return out.layer < NL;
  }
  if (s.layer[0] != 'M')
    return false;
  out.kind = FixedRect::Metal;
  out.layer = s.layer[1] - '2';
  return true;
}
namespace {
struct MetalReach {
  int c1, c2, a, b, reach, extra, tipReach;
};
MetalReach metalReach(const FixedRect &f) {
  int l = f.layer;
  bool h = LI[l].vert;
  MetalReach m{(h ? f.y1 : f.x1) * KS, (h ? f.y2 : f.x2) * KS, (h ? f.x1 : f.y1) * KS, (h ? f.x2 : f.y2) * KS,
               3 * LI[l].w / 2, 0, INT_MIN};
  // Imported fixed PG and blockages can have wide, off-track polygons.
  // Include their corner/end and wide-metal spacing in the exclusion.
  if (f.conservative) {
    // M2/M3 have no wide-wire PRL spacing table. M4 and above use
    // three widths beside a wide polygon. isFree already supplies the
    // longitudinal EOL spacing, so add only the excess at either end.
    int sideGap = asap7::fixedSideSpacingNm(l, min(m.c2 - m.c1, m.b - m.a) / KS) * KS;
    int endGap = LI[l].S;
    if (l >= 2) {
      sideGap = max(sideGap, asap7::cornerNm[l] * KS);
      endGap = max(sideGap, max(LI[l].S, 48 * KS));
    } else if (m.c2 - m.c1 != LI[l].w || !onTrack(l, m.c1 + LI[l].ext)) {
      sideGap = asap7::cornerNm[l] * KS;
    }
    m.reach = LI[l].ext + sideGap;
    m.extra = max(0, endGap - LI[l].S);
    if (l == 2 || l == 3)
      m.tipReach = LI[l].ext + asap7::pitchNm[l] * KS;
  }
  return m;
}
// Install one prepared rectangle on the routing tracks with index in
// [first, last). Fixed-end records go to `ends`.
void applyFixed(const FixedRect &f, int first, int last, unordered_map<int, FixedEnds> &ends) {
  if (f.kind == FixedRect::Pad) {
    preventCut(0, {"", f.x1, f.y1, f.x2, f.y2}, 9, 11);
    return;
  }
  if (f.kind == FixedRect::Cut) {
    int k = f.layer;
    if (!f.conservative && k == 0 && (f.x2 - f.x1 == 18 || f.x2 - f.x1 == 19) && f.y2 - f.y1 == 18 &&
        (f.y1 + f.y2) / 2 >= 0 && (f.x1 + f.x2) / 2 >= 0 && (f.y1 + f.y2) / 2 <= DIEX / KS &&
        (f.x1 + f.x2) / 2 <= DIEY / KS)
      CUT[0].add((f.y1 + f.y2) / 2 * KS, (f.x1 + f.x2) / 2 * KS, f.owner);
    else
      preventCut(k, {"", f.x1, f.y1, f.x2, f.y2}, CI[k].c / (2 * KS) + CI[k].s / KS,
                 CI[k].c / (2 * KS) + CI[k].s / KS);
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
    OCC[l].add(t, a - extra, b + extra, f.owner,
               !f.conservative || (c1 == t - LI[l].ext && c2 == t + LI[l].ext && !extra));
  }
}
} // namespace
void installFixed(Shape s, int owner, bool conservative) {
  FixedRect f;
  if (!prepareFixed(move(s), owner, conservative, f))
    return;
  if (f.kind == FixedRect::Metal && f.conservative)
    OCC[f.layer].overlappingFixed = true;
  applyFixed(f, 0, INT_MAX, fixedEnds[f.kind == FixedRect::Metal ? f.layer : 0]);
}
void installFixedBatch(const vector<vector<FixedRect>> &chunks, const vector<CutRun> &runs) {
  // Each cut grid takes its rectangles in order. Metal splits further by
  // track: an interval touches only the bins of its own track. Every track
  // thus sees the serial sequence of insertions.
  constexpr int pieces = 32;
  auto isCut = [](const string &layer) {
    return layer.size() == 2 && layer[0] == 'V' && layer[1] >= '1' && layer[1] - '1' < NL;
  };
  struct Partition {
    array<vector<const FixedRect *>, NL *(pieces + 1)> jobs;
    array<bool, NL> conservative{};
    array<vector<const CutRun *>, NL> runs;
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
          part.jobs[f.kind == FixedRect::Pad ? 0 : f.layer].push_back(&f);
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
        part.runs[runs[j].first.layer[1] - '1'].push_back(&runs[j]);
  }
  for (const auto &part : parts)
    for (int l = 0; l < NL; ++l)
      OCC[l].overlappingFixed |= part.conservative[l];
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
      int lo = min(at, q) - LI[l].pad, hi = max(at, q) + LI[l].pad;
      int half = max(LI[next].pad, asap7::minLengthNm[next] * KS / 2);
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
void reservePorts() {
  constexpr int reach = 3000;
  for (size_t i = 0; i < NETS.size(); ++i)
    for (auto &t : NETS[i].terms)
      if (t.macroPort) {
        if (t.macroExit[0] < 0)
          reserveMacroExit(i, t, {-1, 0, 0});
      } else if (t.ioL >= 0) {
        int l = t.ioL, a = t.ioa, p = LI[l].pad;
        bool lower = a < (LI[l].vert ? DIEY : DIEX) / 2;
        int lo = a - p - (lower ? 0 : reach), hi = a + p + (lower ? reach : 0);
        if (OCC[l].isFree(t.iot, lo, hi, i))
          OCC[l].add(t.iot, lo, hi, i);
      }
}
} // namespace brx::io
