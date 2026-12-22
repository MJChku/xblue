// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/io/board_input.hpp"
#include "brx/occupancy.hpp"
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
  for (int t = trackCeil(k, lo); onTrack(k, t) && t <= hi; t = trackStep(k, t, 1))
    g.exclusions[t].push_back({a, b});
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
      preventCut(0, s, 9 + 31, 11 + 31);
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
    int gap = max(3 * LI[l].w, LI[l].S);
    reach = LI[l].ext + gap;
    extra = gap;
  }
  for (int t = trackCeil(l, c1 - reach + 1); onTrack(l, t) && t < c2 + reach; t = trackStep(l, t, 1))
    OCC[l].add(t, a - extra, b + extra, owner);
}
void reservePorts() {
  constexpr int reach = 3000;
  for (size_t i = 0; i < NETS.size(); ++i)
    for (const auto &t : NETS[i].terms)
      if (t.ioL >= 0) {
        int l = t.ioL, a = t.ioa, p = LI[l].pad;
        bool lower = a < (LI[l].vert ? DIEY : DIEX) / 2;
        int lo = a - p - (lower ? 0 : reach), hi = a + p + (lower ? reach : 0);
        if (OCC[l].isFree(t.iot, lo, hi, i))
          OCC[l].add(t.iot, lo, hi, i);
      }
}
} // namespace brx::io
