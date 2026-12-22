// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/asap7/dimensions.hpp"

namespace asap7 {
inline constexpr int cornerNm[] = {20, 20, 40, 40, 40, 40};
inline bool facingEnds(int gap, int layer) { return gap >= 0 && gap < cornerNm[layer] * scale; }
} // namespace asap7
