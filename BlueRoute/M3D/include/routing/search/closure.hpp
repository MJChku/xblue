// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/core/types.hpp"

namespace routing {

struct Closure {
 struct Arc {int to,reverse,capacity;};
 vector<vector<Arc>> graph;
 vector<int> level,next,queue;
 void reset(int n){
   if(int(graph.size())<n)graph.resize(n);
   for(int i=0;i<n;++i)graph[i].clear();
   level.resize(n);next.resize(n);queue.resize(n);
 }
 void arc(int u,int v,int cap){
   int i=graph[u].size(),j=graph[v].size();
   graph[u].push_back({v,j,cap});graph[v].push_back({u,i,0});
 }
 bool levels(int s,int t){
   fill(level.begin(),level.end(),-1);level[s]=0;int lo=0,hi=0;queue[hi++]=s;
   while(lo<hi){
     int v=queue[lo++];
     for(auto &e:graph[v])if(e.capacity && level[e.to]<0){
       level[e.to]=level[v]+1;queue[hi++]=e.to;
     }
   }
   return level[t]>=0;
 }
 int send(int v,int t,int f){
   if(v==t)return f;
   for(int &i=next[v];i<(int)graph[v].size();++i){
     auto &e=graph[v][i];if(!e.capacity || level[e.to]!=level[v]+1)continue;
     int used=send(e.to,t,min(f,e.capacity));
     if(used){e.capacity-=used;graph[e.to][e.reverse].capacity+=used;return used;}
   }
   return 0;
 }
 void solve(int s,int t){
   while(levels(s,t)){fill(next.begin(),next.end(),0);while(send(s,t,1000000000)){}}
 }
};

} // namespace routing
