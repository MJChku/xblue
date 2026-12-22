// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/io/board_input.hpp"
#include "brx/occupancy.hpp"
#include "brx/fixed_tips.hpp"
namespace brx::io {
void installTracks(const Design &d) {
  DIEX = d.height * KS;
  DIEY = d.width * KS;
  for (int l = 0; l < NL; ++l) {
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
    OCC[l].init(l, ly.vert ? DIEY : DIEX);
    CUT[l].init(l);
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
void installFixed(Shape s, int owner, bool conservative) {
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
  if (s.layer == "M1") {
    if (conservative)
      // Every new M1 via pad is enclosed in pre-existing pin metal.
      // Its metal adds no lateral spacing demand to the original M1 layout.
      preventCut(0, s, 9, 11);
    return;
  }
  if (s.layer.size() != 2 || s.layer[1] < '1' || s.layer[1] > '7')
    return;
  if (s.layer[0] == 'V') {
    int k = s.layer[1] - '1';
    if (k >= NL)
      return;
    if (!conservative && s.layer == "V1" && (s.x2 - s.x1 == 18 || s.x2 - s.x1 == 19) && s.y2 - s.y1 == 18 &&
        (s.y1 + s.y2) / 2 >= 0 && (s.x1 + s.x2) / 2 >= 0 && (s.y1 + s.y2) / 2 <= DIEX / KS &&
        (s.x1 + s.x2) / 2 <= DIEY / KS)
      CUT[0].add((s.y1 + s.y2) / 2 * KS, (s.x1 + s.x2) / 2 * KS, owner);
    else
      preventCut(k, s, CI[k].c / (2 * KS) + CI[k].s / KS, CI[k].c / (2 * KS) + CI[k].s / KS);
    return;
  }
  if (s.layer[0] != 'M')
    return;
  int l = s.layer[1] - '2';
  bool h = LI[l].vert;
  int c1 = (h ? s.y1 : s.x1) * KS, c2 = (h ? s.y2 : s.x2) * KS, a = (h ? s.x1 : s.y1) * KS,
      b = (h ? s.x2 : s.y2) * KS;
  // Imported fixed PG and blockages can have wide, off-track polygons.
  // Include their corner/end and wide-metal spacing in the exclusion.
  int reach = 3 * LI[l].w / 2, extra = 0;
  if (conservative) {
    OCC[l].overlappingFixed = true;
    // M2/M3 have no wide-wire PRL spacing table. M4 and above use
    // three widths beside a wide polygon. isFree already supplies the
    // longitudinal EOL spacing, so add only the excess at either end.
    int sideGap = asap7::fixedSideSpacingNm(l, min(c2 - c1, b - a) / KS) * KS;
    int endGap = LI[l].S;
    if (l >= 2) {
      sideGap = max(sideGap, asap7::cornerNm[l] * KS);
      endGap = max(sideGap, max(LI[l].S, 48 * KS));
    } else if (c2 - c1 != LI[l].w || !onTrack(l, c1 + LI[l].ext)) {
      sideGap = asap7::cornerNm[l] * KS;
    }
    reach = LI[l].ext + sideGap;
    extra = max(0, endGap - LI[l].S);
  }
  if (conservative && (l == 2 || l == 3)) {
    int tipReach = LI[l].ext + asap7::pitchNm[l] * KS;
    for (int t = trackCeil(l,c1-tipReach+1); onTrack(l,t) && t<c2+tipReach; t=trackStep(l,t,1))
      if(t <= c1-reach || t >= c2+reach)
        recordFixedEnds(l,t,a,b);
  }
  for (int t = trackCeil(l, c1 - reach + 1); onTrack(l, t) && t < c2 + reach; t = trackStep(l, t, 1))
    OCC[l].add(t, a - extra, b + extra, owner,
               !conservative || (c1 == t - LI[l].ext && c2 == t + LI[l].ext && !extra));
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
