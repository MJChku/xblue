// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/search/wave.hpp"

namespace routing {

// The bounded relay search uses the same pop order as Search. Its padded
// board separates fee preparation from the six-neighbor relaxation loop.
struct RepairGrid {
    int stride=0, plane=0, size=0;
    int dir[12]{};
    vector<int> index, original, layer;
    vector<int> boundIndex;
    int boundDirection[12]{};
    vector<array<int,12>> step;
    vector<unsigned short> planar;
    vector<vector<unsigned short>> lowerTo;
    void init();
};

inline RepairGrid repairGrid;

struct RepairWave {
    vector<int> available, distance, parent, owner, entry, head;
    vector<PackedWave::Ticket> tickets;
    LifoBuckets buckets;
    CompactWave compact;
    bool small=false;
    int maxStep=0;
    const Layout* board=nullptr;
    const vector<int>* group=nullptr;
    const vector<int>* ban=nullptr;
    int net=0,stamp=0,fee=0;
    bool wideReady=false;
    void prepareWide(const RepairGrid& grid);
    vector<int> chargeTable;
    void prepare(const RepairGrid&, const Layout&, int net, const vector<int>& group,
                 const vector<int>& ban, int stamp, int toll);
    bool path(const RepairGrid&, const Edges& sources, const vector<int>& depth,
              int target, int cap, int rotation, int toll);
};

} // namespace routing
