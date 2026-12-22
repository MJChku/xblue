// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/asap7/minimum_width.hpp"
namespace asap7 {
// Default-width routing has a lateral spacing requirement equal to its width.
inline constexpr int parallelSpacingNm(int l) { return 2 * halfWidthNm[l]; }
} // namespace asap7
