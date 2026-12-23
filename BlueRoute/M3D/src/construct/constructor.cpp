// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/construct/constructor.hpp"
#include "routing/construct/skeleton.hpp"
#include "routing/parallel/worker.hpp"

namespace routing {
namespace {
void selectRanked(SkeletonBuilder& builder, const CompletionRequest& req) {
    if (req.ranked.empty()) return;
    const int take = min(int(req.ranked.size()), config.CANDIDATES);
    builder.replay = req.ranked[(req.workerId + req.attempt) % take].get();
    builder.donors = {builder.replay};
    const int count = min(7, int(req.ranked.size()));
    for (int j = 0; j < count; ++j) {
        const auto* other = req.ranked[(j + req.workerId) % req.ranked.size()].get();
        if (other != builder.replay) builder.donors.push_back(other);
    }
}

bool completeScaffold(SkeletonBuilder& builder, const CompletionRequest& req) {
    builder.stagedFinish = (req.workerId / 2 + req.attempt) % 3 == 0;
    tset(2,0);
    return builder.construct(req.mode, req.deadline);
}

class DirectConstructor final : public Constructor {
    bool complete(SkeletonBuilder& builder, Worker&, CompletionRequest& req) const override {
        if (req.pilot) {
            builder.replay = req.pilot;
            builder.donors.assign(6, req.pilot);
            builder.family = 6 < config.SPATIAL;
        } else {
            selectRanked(builder, req);
        }
        return completeScaffold(builder, req);
    }
};

class RankedConstructor final : public Constructor {
    bool complete(SkeletonBuilder& builder, Worker& w, CompletionRequest& req) const override {
        selectRanked(builder, req);
        if (req.attempt > 0 && req.workerId % 4 != 0 && config.FOCUSED)
            req.mode = (w.rnd(2) ? 9 : 3) + 12*w.rnd(10);
        return completeScaffold(builder, req);
    }
};
}
const Constructor& directConstructor() { static const DirectConstructor strategy; return strategy; }
const Constructor& rankedConstructor() { static const RankedConstructor strategy; return strategy; }
}
