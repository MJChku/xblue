// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/tech.hpp"
struct Cand {
  int x, y, via; // 0 lands on M1 through VIA12, 2 lands on an M2 pin.
};
struct Term {
  vector<Cand> refineAccess;      // legal on-track LEF accesses retained for post-route trials
  vector<Cand> acc;               // pin access candidates (cell pins)
  int ioL = -1, iot = 0, ioa = 0; // IO port: layer, track, along
  bool macroPort = false;
  bool needsLanding = false; // private macro cut must retain minimum-area metal at the access
  int escapeColumn = -1;
  array<int, 3> macroExit{-1, 0, 0}; // provisional cut beyond an immutable boundary lead
  int chosen = -1;
  vector<array<int, 4>> resv; // soft reservations (L, t, lo, hi) released once the term is connected
};
struct Seg {
  int L, t, a, b;
};
enum class ViaForm { standard, enclosedM4, leftM6, rightM6 };
struct Via {
  int k, x, y;
  ViaForm form = ViaForm::standard;
};
struct Net {
  string name;
  vector<Term> terms;
  int routingTop = 3; // VIA56 on a default M6 wire fails the foundry GDS deck.
  int drv = -1;       // driving term (cell output / input port)
  bool pd = false;    // Prim-Dijkstra tree (path lengths from the driver below)
  vector<long long> plT;
  vector<array<long long, 2>> plS;
  int bx0, by0, bx1, by1;
  long long hpwl;
  // route
  vector<Seg> segs;
  vector<Via> vias;
  vector<Seg> accessLandings; // fitted pads held apart from the signal tree during attachment
  vector<Seg> leads; // immutable macro boundary wires, stored as actual centerlines
  vector<Via> leadCuts;
  vector<pair<int, Cand>> additionalAccess; // multiple legal contacts to a connected LEF terminal
  int opens = 0;
  vector<char> inTree;
  vector<char> failedT;
  vector<array<int, 4>> haloIv;                 // halo intervals claimed (L, t, lo, hi)
  bool halo = false, crit = false, ndr = false; // ndr: CTS net with a double-spacing NONDEFAULTRULE
  size_t haloN = 0;                             // segments already surrounded by a halo
  int pu = -1, pw[4] = {0, 0, 0, 0}; // pending connection (term, window) for connection-level scheduling
};
inline vector<Net> NETS;

inline int termX(const Term &t, int c) {
  if (t.ioL >= 0)
    return LI[t.ioL].vert ? t.iot : t.ioa;
  return t.acc[c].x;
}
inline int termY(const Term &t, int c) {
  if (t.ioL >= 0)
    return LI[t.ioL].vert ? t.ioa : t.iot;
  return t.acc[c].y;
}
inline int ncand(const Term &t) { return t.ioL >= 0 ? 1 : (int)t.acc.size(); }
