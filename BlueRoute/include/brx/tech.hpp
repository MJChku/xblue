// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/rules.hpp"
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
inline double now() {
  return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();
}

// ASAP7 track and cut geometry.
const int NL = 6;
struct LayerInfo {
  const char *name;
  bool vert;
  int w, S, pad, ext;
  int t0, tp, tn; // tracks (cross coordinate)
};
// ASAP7 (1 DBU = 1 nm): S = same-track gap (RULES.md R1), pad = via pad half-length along the track, ext =
// half width Construction works in transposed axes and eighths of a nanometre.
inline constexpr int KS = asap7::scale;
inline const int WDESC = 700, HOPDA = 1500;
inline LayerInfo makeLayer(int l, const char *name) {
  const int ext = asap7::halfWidthNm[l] * KS;
  const int pad = std::max(asap7::upperPadNm[l], l + 1 < NL ? asap7::lowerPadNm[l + 1] : 0) * KS;
  return {name, (l % 2) == 0, 2 * ext, asap7::gapNm[l] * KS, pad, ext, 0, 0, 0};
}
inline LayerInfo LI[NL] = {makeLayer(0, "M2"), makeLayer(1, "M3"), makeLayer(2, "M4"),
                           makeLayer(3, "M5"), makeLayer(4, "M6"), makeLayer(5, "M7")};
// cut k: 0=via1 (M1-M2), k = via(k+1) between layer k-1 and k
struct CutInfo {
  int c, s;
  const char *name, *bot;
};
// cut size c (larger side) and spacing s, chosen so CutGrid reproduces RULES.md R4 on the track grid
inline CutInfo CI[NL] = {{144, 144, "VIA12", "M1"}, {144, 144, "VIA23", "M2"}, {192, 272, "VIA34", "M3"},
                         {192, 272, "VIA45", "M4"}, {256, 272, "VIA56", "M5"}, {256, 272, "VIA67", "M6"}};
inline int DIEX, DIEY;
inline vector<int> TRK[NL], TIX[NL];
inline bool onTrack(int L, int v) { return v >= 0 && v < (int)TIX[L].size() && TIX[L][v] >= 0; }
inline int trackIdx(int L, int v) { return TIX[L][v]; }
// First track index in each 256-DBU block. A block is smaller than a
// calibrated ASAP7 pitch. Keep binary search for manually built grids.
inline vector<int> firstTrackInBlock[NL];
inline int lowerTrackIndex(int L, int v) {
  const auto &tracks = TRK[L];
  const auto &blocks = firstTrackInBlock[L];
  if (blocks.empty())
    return lower_bound(tracks.begin(), tracks.end(), v) - tracks.begin();
  if (v < 0)
    return 0;
  size_t block = unsigned(v) >> 8;
  if (block >= blocks.size())
    return tracks.size();
  int i = blocks[block];
  return i < int(tracks.size()) && tracks[i] < v ? i + 1 : i;
}
inline int trackCeil(int L, int v) {
  const auto &tracks = TRK[L];
  int i = lowerTrackIndex(L, v);
  return i == int(tracks.size()) ? tracks.back() + LI[L].tp : tracks[i];
}
inline int trackFloor(int L, int v) {
  const auto &tracks = TRK[L];
  int i = lowerTrackIndex(L, v);
  if (i < int(tracks.size()) && tracks[i] == v)
    return v;
  return i ? tracks[i - 1] : tracks.front() - LI[L].tp;
}
// the track d steps away from track t (t must be a track); INT_MIN/2 if outside
inline int trackStep(int L, int t, int d) {
  if (!onTrack(L, t))
    return INT_MIN / 2;
  int i = TIX[L][t] + d;
  if (i < 0 || i >= (int)TRK[L].size())
    return INT_MIN / 2;
  return TRK[L][i];
}
