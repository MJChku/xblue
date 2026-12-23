// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/core/types.hpp"
#include "routing/schedule/clock.hpp"

namespace routing {

struct TEv{float t;int score;unsigned char th,stage,kind,cyc;unsigned short nets,aux;};

inline thread_local int tStage=0,tCycle=0;

inline thread_local double traceEnd=0;

struct TraceData {
    vector<TEv> tbuf[16];
    double tStart=0;
    bool tOn=false;
};
extern TraceData* traceData;

inline thread_local float lastTime=0;
inline void tlog(int kind,int score,int nets,int aux=0){
  if(!traceData->tOn)return;int id=omp_get_thread_num();if(id<0||id>=16)return;
  // A move can finish just beyond its virtual slice. Preserve emission
  // order when the next synchronized slice resets the local clock.
  lastTime=max(lastTime,float(min(virtualTime(),traceEnd)-traceData->tStart));
  traceData->tbuf[id].push_back({lastTime,score,(unsigned char)id,(unsigned char)tStage,(unsigned char)kind,(unsigned char)tCycle,(unsigned short)min(nets,65535),(unsigned short)min(max(aux,0),65535)});
}

inline void tset(int stage,int score){setMeter(stage);tStage=stage;tlog(1,score,0);}

} // namespace routing
