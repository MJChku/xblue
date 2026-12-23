// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/core/layout.hpp"

namespace routing {
class ForestTrial {
public:
    explicit ForestTrial(Layout& layout) : board_(layout), trees_(layout.trees), before_(layout.score) {}
    int delta() const { return board_.score - before_; }

    // The caller supplies the matching restore policy. Full board reconstruction
    // charges virtual work, while replacing only changed trees has no such charge.
    template<class Restore>
    bool applyIf(bool accepted, Restore restore) {
        if (!accepted) restore(board_, trees_);
        return accepted;
    }
private:
    Layout& board_;
    vector<Ptr> trees_;
    int before_;
};
}
