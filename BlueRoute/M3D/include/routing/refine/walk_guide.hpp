// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/core/layout.hpp"

namespace routing {
// Distance through the pass-start board, relaxed by geometrical distance.
// Tables never modify physical edge costs or the live occupancy test.
struct WalkGuide {
    vector<vector<uint16_t>> distance;
    explicit WalkGuide(const Layout& base, int threads);
};
inline thread_local const WalkGuide* walkGuide=nullptr;
}
