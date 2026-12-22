// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/asap7/dimensions.hpp"
#include <algorithm>
#include <cstdlib>

namespace asap7 {
inline bool cutConflict(int k, int dx, int dy) {
  // Width and height in construction's transposed axes.
  constexpr int width[] = {18, 18, 24, 24, 32, 32}, height[] = {18, 18, 18, 24, 24, 32};
  bool diagonal = dx != 0 && dy != 0;
  dx = std::max(0, std::abs(dx) - width[k] * scale);
  dy = std::max(0, std::abs(dy) - height[k] * scale);
  int space = (k == 0 && diagonal ? 27 : k < 2 ? 18 : 34) * scale;
  return 1LL * dx * dx + 1LL * dy * dy < 1LL * space * space;
}
} // namespace asap7
