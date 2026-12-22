// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/io/design.hpp"
#include "brx/physical.hpp"
namespace brx::io {
void installTracks(const Design &);
void installFixed(Shape, int owner, bool conservative);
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
