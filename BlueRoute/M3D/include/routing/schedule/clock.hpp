// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/config/config.hpp"
#include "routing/core/types.hpp"

namespace routing {

// Work weights approximate the relative costs of grid expansion, board scans,
// and short decisions. They count operations independently of machine speed.

struct WorkClock {
    uint64_t units=0, prevUnits=0, baseUnits=0;
    double baseTime=0, unitSeconds=1.e-6;
    int meterStage=0;
};
inline thread_local WorkClock workClock;

struct Sample { uint64_t units=0; };

// Fixed stage rates are part of the configuration. Stage changes preserve
// fractional virtual time. TRACE only observes the clock.
inline const int rate[24]={1000000,4790315,2929973,2595022,268820,1690619,4221592,952763,4246245,4612553,1739434,3001296,4078215,5493875,5784631,5649771,2382838,5000000,1120109,5411565,5600960,605786,5881942,5383626};

// All deadlines use coordinates on a 119-part work budget. Stage j charges
// 1/rate[j] reference steps per raw event. Increasing the budget therefore
// stretches every deadline, including nested searches, by the same factor.
inline constexpr double scheduleParts=119.;

inline double budgetScale=1, gridScale=1, exchangeQuantum=1.5;

inline int gridLength(int reference){return max(1,int(reference*gridScale+.5));}

inline const int speed=clamp(config.WORKPCT,1,500);

inline double virtualTime(){return workClock.baseTime+(workClock.units-workClock.baseUnits)*workClock.unitSeconds;}

inline void setVirtual(double t){workClock.baseTime=t;workClock.baseUnits=workClock.units;}

void setMeter(int stage);

inline double seconds(){workClock.units+=32;return virtualTime();}

struct WorkSamples {
    Sample samples[16][32];
};
extern WorkSamples* workSamples;

} // namespace routing
