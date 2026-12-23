// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/core/tree.hpp"

namespace routing {
int treeDelay(const Case& instance, int net, const Edges& edges, std::vector<int>& depth) {
    int total = 0;
    for (const auto& [vertex, parent] : edges) {
        depth[vertex] = parent < 0 ? 0 : depth[parent] + instance.edgeDelay(parent, vertex);
        if (instance.sinkOwner[vertex] == net) total += depth[vertex];
    }
    return total;
}
}
