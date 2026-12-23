// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/core/types.hpp"
#include "routing/refine/push.hpp"

namespace routing {

// Both kinds of proposal use the same fixed-port, same-layer blocker search.
// Temporary reservations keep recursive shoves out of the entire incoming path.
struct CompactStats {
 long long pullTries=0,pulls=0,corridorTries=0,corridors=0,shoves=0,recursive=0,up=0,delta=0;
 void add(const CompactStats &s){
   pullTries+=s.pullTries;pulls+=s.pulls;corridorTries+=s.corridorTries;corridors+=s.corridors;
   shoves+=s.shoves;recursive+=s.recursive;up+=s.up;delta+=s.delta;
 }
};

// Both kinds of proposal use the same fixed-port, same-layer blocker search.
// Temporary reservations keep recursive shoves out of the entire incoming path.

struct CompactionCounters {
    CompactStats compactStats[2];
    long long freshCalls=0,freshFits=0,freshSaved=0;
};
extern CompactionCounters* compactionCounters;

struct CorridorCompactor {
 Worker &w;
 Layout &a;
 bool opening;
 CompactStats stats;
 vector<int> reservation=vector<int>(V),ownMark=vector<int>(V),tube=vector<int>(V);
 vector<bool> busy=vector<bool>(N),longNet=vector<bool>(N);
 int stamp=0,numShoves=0,deepShoves=0,shovePrice=0;
 int maxDepth=clamp(config.COMPACTDEPTH,1,4);
 int purePercent=clamp(config.COMPACTPURE,0,100);
 static int xyDist(int u,int v){return abs(px[u]-px[v])+abs(py[u]-py[v]);}
 static bool fast(int v){return pz[v]==L/2 || pz[v]==(L-1)/2;}
 CorridorCompactor(Worker &worker,bool open=false):w(worker),a(w.a),opening(open){
   for(int n=0;n<N;n++){
     auto pins=nets[n].sink;pins.push_back(nets[n].root);
     for(int v:pins)for(int u:pins)if(xyDist(u,v)>16)longNet[n]=true;
   }
 }
 ~CorridorCompactor(){
   if(partialLayout)return;
   #pragma omp critical(compact_counts)
   compactionCounters->compactStats[opening].add(stats);
 }
 bool movable(int v)const{
   return fast(v) && a.interior(v) && pz[a.parent[v]]==pz[v] && pz[a.kid[v]]==pz[v];
 }

 bool movableColumn(int v)const{
   return fast(v) && a.interior(v) && (pz[a.parent[v]]!=pz[v] || pz[a.kid[v]]!=pz[v]);
 }
 // Translate an intervening via column together with the planar leads at its
 // two ends. Each donor retains its original layer sequence and fixed ports.
 bool shiftColumn(int contact,int depth);

 // Try both signs on each planar axis. The port-interval solver moves whole
 // connected tracks and translates their vias without changing their layers.
 DirectedPush *band=nullptr;
 void readyBand(){
   auto& engine=w.compactionEngine;
   if(!engine)engine=make_shared<DirectedPush>(w);
   band=engine.get();band->refresh();
 }
 vector<int> quoteTag=vector<int>(V),quoteFee=vector<int>(V);
 vector<int> detached=vector<int>(V);
 int quoteEpoch=0,leadNet=-1,preferred=-1;double temp=0;
 int reattach=clamp(config.REATTACH,0,100);
 bool paid=false,partialLayout=false;
 void labelBand(int dir){
   auto &b=*band;
   b.axis=dir/2;b.ax=&b.axes[b.axis];b.sign=dir%2?1:-1;b.markRoute();
 }
 bool shortBand();
 int quote(int v);
 bool shiftBand(int n,const vector<int>&old,const vector<int>&path);

 // Some intervals have to move in opposite directions. Hold the entire
 // incoming path vacant while pushing one connected set at a time; retain
 // a snapshot of every donor until the new target branch has been priced.
 bool mixedBand(int n,const vector<int>&old,const vector<int>&path);
 // A shallow side track is cheaper when it already has free space. The exact
 // charge is evaluated after every affected net has its new tree installed.
 int passage(int v,int depth)const;
 void markOld(const vector<int>&old){++stamp;for(int v:old)ownMark[v]=stamp;}
 vector<int> pathTo(int goal){
   vector<int> path;
   for(int v=goal;v>=0;v=w.q.par[v])path.push_back(v);
   reverse(path.begin(),path.end());return path;
 }
 void splice(int n,const vector<int>&old,const vector<int>&path);
 // A displaced port-to-port section stays on its original layer, inside a
 // Manhattan tube of radius 1..3. Endpoints always belong to the retained tree.
 bool shove(int contact,int depth);
 bool clear(const vector<int>&path,int n,int depth){
   for(int v:path)++reservation[v];
   bool fit=true;
   for(int v:path)if(a.owner[v]>=0 && a.owner[v]!=n && !shove(v,depth)){fit=false;break;}
   for(int v:path)--reservation[v];
   return fit;
 }
 int follow=-1,followNet=-1,followTries=0;
 int choose();
 vector<int> slowChain(int v){
   int p=a.parent[v];vector<int> old{p};
   while(a.interior(p) && !fast(p)){p=a.parent[p];old.push_back(p);}
   reverse(old.begin(),old.end());old.push_back(v);
   while(a.interior(v) && !fast(v)){v=a.kid[v];old.push_back(v);}
   return old;
 }
 bool pull(int anchor);

 // Restrict the transaction to the newest terminal branch. Keep the complete
 // pre-attachment scaffold, including its pending ports, and let A* start at
 // any retained site. Only non-pin interior vertices of this branch disappear.
 bool newLanding(int n,int tip,const Ptr &retained,int initial);
 bool openCorridor(int anchor);
 bool step(double temperature);
};

// On a partial layout, the just-planted branch is the only target. All the
// other nets keep their current landing points, including unfinished stems.

void pullFreshBranch(Worker &w,Layout &layout,int n,int tip,double limit,const Ptr &retained);

void compactWindow(Worker &w,double stop,bool shared);

} // namespace routing
