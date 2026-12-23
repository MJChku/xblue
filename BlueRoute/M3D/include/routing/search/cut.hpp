// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/core/geometry.hpp"
#include "routing/core/types.hpp"

namespace routing {

// A two-row slice through six layers has twelve sites. Cache a shortest
// path tree for every available-site mask and entrance. All slice searches
// use physical edge delay. Multiple weighted exits share one rooted tree.
struct MicroSP { array<unsigned short,12> d, path; array<signed char,12> parent; };

inline vector<array<MicroSP,12>> slicePaths;

void initMicro();

// Integral s-t cut. A threshold node for coordinate k is on the source side
// exactly when its track coordinate is at least k.
struct CutGraph {
 struct Arc {int to,cap,next;};
 vector<int> head,level,current,queue;
 vector<Arc> arcs;
 CutGraph(int n):head(n,-1),level(n),current(n),queue(n){}
 void edge(int a,int b,int f,int r=0){
   if(a==b || a==1 || b==0){if(!r)return;}
   arcs.push_back({b,f,head[a]});head[a]=arcs.size()-1;
   arcs.push_back({a,r,head[b]});head[b]=arcs.size()-1;
 }
 bool label(){
   fill(level.begin(),level.end(),-1);int l=0,h=0;queue[h++]=0;level[0]=0;
   while(l<h){int u=queue[l++];for(int i=head[u];i>=0;i=arcs[i].next){
     auto &e=arcs[i];if(e.cap && level[e.to]<0){level[e.to]=level[u]+1;queue[h++]=e.to;}
   }}
   return level[1]>=0;
 }
 int push(int u,int cap){
   if(u==1)return cap;
   for(int &i=current[u];i>=0;i=arcs[i].next){auto &e=arcs[i];
     if(e.cap && level[e.to]==level[u]+1){int sent=push(e.to,min(cap,e.cap));
       if(sent){e.cap-=sent;arcs[i^1].cap+=sent;return sent;}
     }
   }
   return 0;
 }
 void solve(){while(label()){current=head;while(push(0,100000000));}}
};

inline bool accessLayer(int z){return z==1 || z==L-2;}

inline bool dieLayer(int z){return z==0 || z==L-1;}

} // namespace routing
