// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include <array>
#include <iosfwd>
#include <string>
#include <vector>

namespace routing {
struct Net {
    int root;
    std::vector<int> sink;
};

struct Case {
    std::string name;
    int width=0, height=0, layers=0, planeSize=0, vertexCount=0, netCount=0, viaDelay=0;
    std::vector<int> layerDelay, x, y, z, pinOwner, shaftOwner, sinkOwner;
    std::vector<std::array<int,6>> neighbors;
    std::vector<Net> nets;

    int edgeDelay(int from, int to) const {
        return z[from] == z[to] ? layerDelay[z[from]] : viaDelay;
    }
};

Case readCase(std::istream& input);
}
