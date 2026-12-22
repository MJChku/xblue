// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/window_rules.hpp"
namespace brx {
bool fitPolygon(int id, Seg &, const View &, bool respectReservations = true);
bool cleanCuts(int id, const Tree &, const View &);
} // namespace brx
