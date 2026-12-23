// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/core/layout.hpp"

namespace routing {
struct WalkCorridors {
    vector<vector<unsigned char>> allowed;
    void update(int n,const Tree& tree);
};
inline thread_local const WalkCorridors* walkCorridors=nullptr;
}
