// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/core/case.hpp"
#include <memory>
#include <utility>

namespace routing {
// The first pair is (driver, -1). Every other parent precedes its children.
using Edges = std::vector<std::pair<int, int>>;
struct Tree {
    Edges edges;
    int score = 0;
    int space = 0;
};
using Ptr = std::shared_ptr<const Tree>;

struct Solution {
    std::vector<Ptr> trees;
    int score = 0;
};

// Callers supply ordered, legal edges and a depth array sized to the case.
// Sink paths charge a shared trunk once for each downstream sink.
int treeDelay(const Case& instance, int net, const Edges& edges, std::vector<int>& depth);
}
