// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/asap7/end_to_end.hpp"
#include "brx/asap7/metal_spacing.hpp"
#include <algorithm>

namespace asap7 {
inline constexpr int gapNm[] = {31, 31, 48, 48, 48, 48};
inline bool separatedEnds(int gapNmValue, int l) {
  return gapNmValue >= std::max({gapNm[l], endToEndNm[l], parallelSpacingNm(l)});
}
// The 46-nm M6 upper landing of VIA56 exposes a short longitudinal
// edge in a partial worker view. Its forward keepout reaches the next track.
inline bool shortSideKeepout(int l, int lo, int hi, int end) {
  return l >= 4 && hi - lo < 50 && end > lo - 32 && end < hi + 32;
}
} // namespace asap7
