// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/refine/move.hpp"
namespace routing::room {
void cycle(Worker& w, double deadline);
void finish(Layout& board, int threads);
void reset();
void report();
Layout readBoard(const string& path);
}
