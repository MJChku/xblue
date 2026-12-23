// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/schedule/clock.hpp"

namespace routing {

void setMeter(int stage){
  double now=virtualTime();setVirtual(now);
  workSamples->samples[omp_get_thread_num()][workClock.meterStage].units+=workClock.units-workClock.prevUnits;
  workClock.meterStage=stage;workClock.prevUnits=workClock.units;workClock.unitSeconds=100./(rate[stage]*double(speed)*budgetScale);
}

} // namespace routing
