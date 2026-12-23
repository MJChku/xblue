// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/config/config.hpp"
#include "routing/core/types.hpp"

namespace routing {

// Round 8 occupied-track exchange and round 10 corridor opening / pull-up.
// Leave each off independently to recover the original proposal schedule.
inline const int excursion=clamp(config.EXCURSION,0,1000);

inline const bool cycleEnabled=excursion>0;

inline const int cycleOrders=3;

inline const bool exchangeEnabled=config.EXCHANGE!=0;

inline const bool corridorEnabled=config.CORRIDOR!=0;

inline const int exchangeRate=clamp(config.APERTURE,0,100);

struct ExchangeCounters {
    atomic<long long> cycleCalls{},cycleFound[5]{},cycleWins[5]{},cycleGain[5]{},cycleReal[5]{},cycleRealGain[5]{},cycleShoved{};
    atomic<long long> holeTrials{0},holeFits{0},holeGain{0};
};
extern ExchangeCounters* exchangeCounters;

} // namespace routing
