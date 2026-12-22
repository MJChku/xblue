// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/io/design.hpp"
#include "brx/physical.hpp"
namespace brx::io {
void installTracks(const Design &);
void installFixed(Shape, int owner, bool conservative);
void installFixedRun(const CutRun &); // as installFixed(element, -2, true) on each element
// A checked fixed rectangle, clearance applied, ready to install.
struct FixedRect {
  enum Kind : char { Pad, Cut, Metal }; // M1 (via1 exclusion), cut layer, routing layer
  int x1, y1, x2, y2, owner;
  Kind kind;
  signed char layer; // cut or routing layer index
  bool conservative;
  int first = 0, last = 0; // metal: range of track indices touched (trackRange)
};
// False when installFixed would install nothing.
bool prepareFixed(Shape, int owner, bool conservative, FixedRect &);
void trackRange(FixedRect &);
// The same state as installFixed on every rectangle in order, then
// installFixedRun on every run.
void installFixedBatch(const vector<vector<FixedRect>> &, const vector<CutRun> &);
void preventCut(int k, const Shape &, int xReach, int yReach);
optional<Seg> fitMacroLanding(int id, int layer, int track, int along);
void installMacroLanding(int id, Seg);
void toggleLandingClaims(bool install);
void attachMacroLandings();
bool reserveMacroExit(int id, Term &, Via arrival);
void toggleMacroClaims(bool install);
void reservePorts();
vector<Cand> accessPoints(const vector<Shape> &);
} // namespace brx::io
