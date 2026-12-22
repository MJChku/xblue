// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/asap7/minimum_width.hpp"
namespace asap7 {
// The 1x M2/M3 LEF has a single side spacing. M4--M7 use the wide
// row of the parallel-run-length table when the smaller span exceeds 1x.
inline constexpr int fixedSideSpacingNm(int layer, int smallerSpanNm) {
  int width = 2 * halfWidthNm[layer];
  return layer >= 2 && smallerSpanNm > width ? 3 * width : width;
}
} // namespace asap7
