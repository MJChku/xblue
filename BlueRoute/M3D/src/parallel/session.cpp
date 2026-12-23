// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/parallel/session.hpp"
#include "routing/construct/preparation.hpp"
#include "routing/construct/planning.hpp"
#include "routing/search/cut.hpp"

namespace routing {
namespace { std::mutex sessionLock; }
ExchangeCounters* exchangeCounters=nullptr;
GroupCounters* groupCounters=nullptr;
ConstructionCounters* constructionCounters=nullptr;
PushCounters* pushCounters=nullptr;
LayerCounters* layerCounters=nullptr;
CompactionCounters* compactionCounters=nullptr;
TransplantData* transplantData=nullptr;
AnnealCounters* annealCounters=nullptr;
CrossoverCounters* crossoverCounters=nullptr;
ExchangeData* exchangeData=nullptr;
ExcursionData* excursionData=nullptr;
TeamCounters* teamCounters=nullptr;
TraceData* traceData=nullptr;
WorkSamples* workSamples=nullptr;

RoutingSession::RoutingSession(const Case& input) : exclusive_(sessionLock) {
    routingCase = input;
    gridTables = {};
    envelopes.clear();
    spatialTopology.clear();
    options.clear();
    waveGrid = {};
    repairGrid = {};
    slicePaths.clear();
    exchangeCounters = &exchangeCounters_;
    groupCounters = &groupCounters_;
    constructionCounters = &constructionCounters_;
    pushCounters = &pushCounters_;
    layerCounters = &layerCounters_;
    compactionCounters = &compactionCounters_;
    transplantData = &transplantData_;
    annealCounters = &annealCounters_;
    crossoverCounters = &crossoverCounters_;
    exchangeData = &exchangeData_;
    excursionData = &excursionData_;
    teamCounters = &teamCounters_;
    traceData = &traceData_;
    workSamples = &workSamples_;
}
RoutingSession::~RoutingSession() {
    exchangeCounters = nullptr;
    groupCounters = nullptr;
    constructionCounters = nullptr;
    pushCounters = nullptr;
    layerCounters = nullptr;
    compactionCounters = nullptr;
    transplantData = nullptr;
    annealCounters = nullptr;
    crossoverCounters = nullptr;
    exchangeData = nullptr;
    excursionData = nullptr;
    teamCounters = nullptr;
    traceData = nullptr;
    workSamples = nullptr;
}
}
