// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/window_rules.hpp"
namespace brx {
bool fitPolygon(int id, Seg &, const View &, bool respectReservations = true,
                pair<int, int> *inspected = nullptr, const pair<int, int> *limit = nullptr);
bool cleanCuts(int id, const Tree &, const View &, bool sorted = false);
} // namespace brx
