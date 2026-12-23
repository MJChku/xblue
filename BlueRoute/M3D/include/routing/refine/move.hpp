// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/parallel/worker.hpp"

namespace routing {

// A target belongs to one worker and one attempt. Draw additional random
// arguments inside the selected proposal to preserve the worker stream.
struct MoveTarget {
    int net, vertex;
    double deadline;
    bool cross = true;
    int axis = 0, across = 0;
    bool walk = false;
    int branchEffort = 3;
};

class MoveTrial {
public:
    MoveTrial(Worker& worker, int before, bool fit)
        : worker_(worker), delta_(worker.a.score - before), fit_(fit) {}

    explicit operator bool() const { return fit_; }
    int delta() const { return delta_; }
    void apply() const { worker_.forget(); }
    void reject() const { worker_.rollback(); }

private:
    Worker& worker_;
    int delta_;
    bool fit_;
};

// Successful proposals have staged their edits in the worker's undo journal.
// The scheduler owns acceptance. No dispatch occurs during grid expansion.
struct Move {
    using Proposal = bool (*)(Worker&, const MoveTarget&);
    Proposal stage;

    MoveTrial propose(Worker& worker, const MoveTarget& target) const {
        const int before = worker.a.score;
        const bool fit = stage(worker, target);
        return {worker, before, fit};
    }
};

namespace moves {
    extern const Move cycle, exchange, fastExchange, group, slide, tight, cut, transfer;
    extern const Move channel, box, relayer, pair, bundle, vacancy;
    extern const Move strip, repack, rebuild, branch, makeRoom, vacancyWalk;
}
}
