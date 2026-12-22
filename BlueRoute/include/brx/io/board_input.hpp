// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/io/design.hpp"
#include "brx/physical.hpp"
namespace brx::io {
void installTracks(const Design &);
void installFixed(Shape, int owner, bool conservative);
void preventCut(int k, const Shape &, int xReach, int yReach);
void reservePorts();
vector<Cand> accessPoints(const vector<Shape> &, int row);
} // namespace brx::io
