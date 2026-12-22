// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/asap7/dimensions.hpp"
#include <algorithm>
namespace asap7 {
// KLayout M4.S.5 and M5.S.5 select facing edges less than 25 nm apart.
inline constexpr int minimumOverlap(int layer) { return layer == 2 || layer == 3 ? 44 * scale : 0; }
inline bool shortOverlap(int l, int a, int b, int c, int d) {
  int overlap = std::min(b, d) - std::max(a, c);
  return overlap > 0 && overlap < minimumOverlap(l);
}
} // namespace asap7
