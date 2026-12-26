// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/rules.hpp"
#include <bits/stdc++.h>
#include <omp.h>
#include <sys/resource.h>
using namespace std;
inline double now() {
  return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();
}
// Process CPU seconds, user and system, all threads: a phase's work, far less
// sensitive than its wall time to other load on the host (measure with
// OMP_WAIT_POLICY=passive, or idle threads spinning count as work). Printed
// as "[cpu] PHASE S s" after each phase's wall time.
inline double cpuNow() {
  rusage u;
  getrusage(RUSAGE_SELF, &u);
  return u.ru_utime.tv_sec + u.ru_stime.tv_sec + 1e-6 * (u.ru_utime.tv_usec + u.ru_stime.tv_usec);
}

// Routing layers and default vias, filled from the technology LEF
// (src/io/technology.cpp). NL is the number of routing layers in use.
inline int NL = 0;
inline int MAXL = 0; // highest routing layer index (NL - 1)
struct LayerInfo {
  string name;
  bool vert;
  int w, S, pad, ext;
  int t0, tp, tn; // tracks (cross coordinate)
};
// S = same-track gap (RULES.md R1), pad = via pad half-length along the track,
// ext = half width. Construction works in transposed axes and eighths of a DBU.
inline const int WDESC = 700, HOPDA = 1500;
inline LayerInfo LI[NLMAX];
// cut k: 0 joins the pin layer and routing layer 0, k joins layers k-1 and k
struct CutInfo {
  int c, s;
  string name, bot; // default via, and the lower layer that names it in DEF
};
// cut size c (larger side) and spacing s, chosen so CutGrid reproduces RULES.md R4 on the track grid
inline CutInfo CI[NLMAX];
// DEF VIAS rectangles (DEF axes) of a default via generated from a LEF
// VIARULE GENERATE; empty when the default via is a LEF VIA.
inline string generatedVia[NLMAX];
// The cell pin layer below routing layer 0, the cut layer name and the DEF
// half sizes of each default cut, and name lookups for the stack in use.
struct PinLayerInfo {
  string name;
  int padHalf = 0, spacing = 0, width = 0; // pin cut pad half-width across the layer; minimum spacing; WIDTH
  vector<pair<int, int>> rows;  // wide-shape spacing rows (width, spacing at the longest run)
};
inline PinLayerInfo PIN;
// A second pin cut via whose pin pad is shaped differently (name empty when
// none): pin pad half sizes across and along the pin layer, and its landing
// on routing layer 0. `generated` holds DEF VIAS rectangles when it comes
// from a VIARULE GENERATE.
struct AlternatePinVia {
  string name, generated;
  int padHalf = 0, padAlong = 0, upperPad = 0, upperCross = 0;
  bool ordinary = false; // same cut and routing-layer-0 landing as the default pin cut via
};
inline AlternatePinVia ALT;
// Ordinary pin access may take the alternative via: only its pin-layer pad
// differs, so routed wires, occupancy and cut spacing are the default's.
inline bool alternatePinAccess() { return ALT.ordinary; }
// Half sizes of a pin cut's pad across and along the pin layer (routing axes).
inline int pinPadAcross(bool alt) { return alt ? ALT.padHalf : PIN.padHalf; }
inline int pinPadAlong(bool alt) { return alt ? ALT.padAlong : rule::lowerPad[0]; }
inline string cutLayerName[NLMAX];
inline int cutHalfX[NLMAX], cutHalfY[NLMAX];
// Layer name -> index. A handful of names: a linear scan beats hashing.
struct LayerIndex {
  vector<pair<string, int>> names;
  void clear() { names.clear(); }
  int &operator[](const string &name) {
    for (auto &[n, i] : names)
      if (n == name)
        return i;
    names.push_back({name, 0});
    return names.back().second;
  }
  int get(const string &name) const {
    const size_t size = name.size();
    const char *c = name.data();
    for (const auto &[n, i] : names)
      if (n.size() == size) {
        size_t q = 0;
        while (q < size && n[q] == c[q])
          ++q;
        if (q == size)
          return i;
      }
    return -1;
  }
};
inline LayerIndex physicalLayers, cutLayers;
// 0 = pin layer, l + 1 = routing layer l, -1 = any other layer.
inline int physicalLayer(const string &name) { return physicalLayers.get(name); }
inline int routingLayer(const string &name) { return physicalLayer(name) - 1; }
inline int cutLayer(const string &name) { return cutLayers.get(name); }
// Cut whose default via must be flush with an end of its upper landing, or
// -1. See src/io/technology.cpp. Nets stay below its upper layer by default.
inline int FLUSH = -1;
// A flush FLUSH cut's upper landing reaches the cut's half size on one side
// and the default landing length less that on the other.
inline int flushNear() { return cutHalfX[FLUSH]; }
inline int flushFar() { return 2 * rule::upperPad[FLUSH] - cutHalfX[FLUSH]; }
// LEF MANUFACTURINGGRID in DBU (1 without one). Off-track access points
// computed from pin centres snap to it.
inline int GRID = 1;
inline int snapGrid(int v) { return GRID > 1 ? int(std::floor((v + GRID / 2.0) / GRID)) * GRID : v; }
// The farthest any via landing reaches along its layer from the cut centre.
inline int viaReach = 0;
// Routing runs in DEF axes with x and y swapped (see transposeInput).
inline bool TRANSPOSED = false;
inline int defaultRoutingTop = 0;
inline int DIEX, DIEY;
inline vector<int> TRK[NLMAX], TIX[NLMAX];
inline bool onTrack(int L, int v) { return v >= 0 && v < (int)TIX[L].size() && TIX[L][v] >= 0; }
inline int trackIdx(int L, int v) { return TIX[L][v]; }
// First track index in each 256-unit block. A block is smaller than the
// track pitch of every layer. Keep binary search for manually built grids.
inline vector<int> firstTrackInBlock[NLMAX];
[[gnu::always_inline]] inline int lowerTrackIndex(int L, int v) {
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
[[gnu::always_inline]] inline int trackCeil(int L, int v) {
  const auto &tracks = TRK[L];
  int i = lowerTrackIndex(L, v);
  return i == int(tracks.size()) ? tracks.back() + LI[L].tp : tracks[i];
}
[[gnu::always_inline]] inline int trackFloor(int L, int v) {
  const auto &tracks = TRK[L];
  int i = lowerTrackIndex(L, v);
  if (i < int(tracks.size()) && tracks[i] == v)
    return v;
  return i ? tracks[i - 1] : tracks.front() - LI[L].tp;
}
// the track d steps away from track t (t must be a track); INT_MIN/2 if outside
[[gnu::always_inline]] inline int trackStep(int L, int t, int d) {
  if (!onTrack(L, t))
    return INT_MIN / 2;
  int i = TIX[L][t] + d;
  if (i < 0 || i >= (int)TRK[L].size())
    return INT_MIN / 2;
  return TRK[L][i];
}
