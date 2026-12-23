// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/core/types.hpp"

namespace routing {

// Fixed-order range reduction and series for the annealing probabilities and
// positive-base construction ranks. ldexp/frexp only adjust the binary exponent.
// Avoid CPU-dispatched transcendental functions changing a nearly tied rank.
inline double routeExp(double x){
  if(x < -745.)return 0.;
  if(x > 709.)return numeric_limits<double>::infinity();
  constexpr double invLn2=1.4426950408889634074;
  constexpr double ln2Hi=0.69314718036912381649,ln2Lo=1.9082149292705877e-10;
  int k=int(x*invLn2+(x<0?-.5:.5));
  double r=(x-k*ln2Hi)-k*ln2Lo;
  double term=1,sum=1;
  for(int i=1;i<=15;i++){term*=r/i;sum+=term;}
  return ldexp(sum,k);
}

inline double routeLog(double x){
  int k=0;double m=frexp(x,&k);
  if(m<0.7071067811865475244){m*=2;--k;}
  double y=(m-1)/(m+1),yy=y*y,term=y,sum=y;
  for(int i=3;i<=25;i+=2){term*=yy;sum+=term/i;}
  return k*0.6931471805599453094+2*sum;
}

inline double routePow(double x,double e){
  if(x==0.)return e==0.?1.:e>0.?0.:numeric_limits<double>::infinity();
  return routeExp(e*routeLog(x));
}

} // namespace routing
