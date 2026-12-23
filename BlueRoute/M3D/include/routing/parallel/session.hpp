// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/refine/exchange_policy.hpp"
#include "routing/parallel/leases.hpp"
#include "routing/construct/skeleton.hpp"
#include "routing/refine/push.hpp"
#include "routing/refine/layer_projection.hpp"
#include "routing/refine/compaction.hpp"
#include "routing/refine/transplant.hpp"
#include "routing/refine/anneal.hpp"
#include "routing/refine/crossover.hpp"
#include "routing/parallel/exchange.hpp"
#include "routing/schedule/excursion.hpp"
#include "routing/parallel/team.hpp"
#include "routing/schedule/trace.hpp"
#include "routing/schedule/clock.hpp"

namespace routing {
// Legacy kernels access these fields from OpenMP regions. A solve owns one
// fresh set of counters, and serializes installation of the process-wide grid.
class RoutingSession {
public:
    explicit RoutingSession(const Case& input);
    ~RoutingSession();
    RoutingSession(const RoutingSession&) = delete;
    RoutingSession& operator=(const RoutingSession&) = delete;

private:
    std::unique_lock<std::mutex> exclusive_;
    ExchangeCounters exchangeCounters_{};
    GroupCounters groupCounters_{};
    ConstructionCounters constructionCounters_{};
    PushCounters pushCounters_{};
    LayerCounters layerCounters_{};
    CompactionCounters compactionCounters_{};
    TransplantData transplantData_{};
    AnnealCounters annealCounters_{};
    CrossoverCounters crossoverCounters_{};
    ExchangeData exchangeData_{};
    ExcursionData excursionData_{};
    TeamCounters teamCounters_{};
    TraceData traceData_{};
    WorkSamples workSamples_{};
};
}
