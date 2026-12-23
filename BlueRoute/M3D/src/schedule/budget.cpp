// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/config/config.hpp"
#include "routing/core/geometry.hpp"
#include "routing/schedule/budget.hpp"
#include "routing/schedule/clock.hpp"

namespace routing {

void configureBudget(){
  long long sinks=0,span=0;
  for(const auto &net:nets){
    int x0=px[net.root],x1=x0,y0=py[net.root],y1=y0;
    for(int v:net.sink){
      x0=min(x0,px[v]);x1=max(x1,px[v]);y0=min(y0,py[v]);y1=max(y1,py[v]);
    }
    sinks+=net.sink.size();span+=x1-x0+y1-y0;
  }
  const long long freeCells=count(pin.begin(),pin.end(),-1);
  string metric=config.SIZEMETRIC;
  double sizeRatio;
  if(metric=="sinks")sizeRatio=double(sinks)/365.;
  else if(metric=="bbox")sizeRatio=double(max(1LL,span))/7844.;
  else if(metric=="free")sizeRatio=double(max(1LL,freeCells))/24045.;
  else {throw std::invalid_argument("Unknown SIZEMETRIC");}
  int multiplier=config.WORKMULT;
  if(multiplier<1||multiplier>4){throw std::invalid_argument("WORKMULT must be 1..4");}
  budgetScale=sizeRatio*multiplier;
  gridScale=sqrt(double(W)*H)/64.;
  // Exchange work scales with linear grid extent. Bound the interval within
  // the stage so sparse and unusually dense instances still exchange.
  exchangeQuantum=max(100,config.QUANTUMMS)*.001*clamp(gridScale/sizeRatio,.5,2.);
  fprintf(stderr,"size metric=%s sinks=%lld bbox=%lld free=%lld grid=%.9g "
          "budgetScale=%.9g quantum=%.9g normalizedBudget=%.9g\n",
          metric.c_str(),sinks,span,freeCells,gridScale,budgetScale,exchangeQuantum,
          scheduleParts*double(speed)*.01*budgetScale);
}

} // namespace routing
