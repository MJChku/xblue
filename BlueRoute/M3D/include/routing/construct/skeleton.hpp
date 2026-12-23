// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/construct/scaffold.hpp"
#include "routing/core/math.hpp"
#include "routing/core/types.hpp"
#include "routing/schedule/clock.hpp"
#include "routing/schedule/trace.hpp"
#include "routing/search/cut.hpp"
#include "routing/search/wave.hpp"

namespace routing {

struct Worker;
struct SkeletonBuilder {
 Worker& repairWorker;
 vector<int> crossing=vector<int>(V);
 int family=0;
 bool relieved=false;
 bool reverseEmbedding=false;
 Layout a;
 Search q;
 mt19937 rng;
 vector<int> locked,denied,removed,sub;
 int lseq=0,bseq=0,rseq=0,sseq=0;
 vector<int> modified;
 vector<double> promotion=vector<double>(N,1.0);
 vector<int> orderUsed,parentOrder,regret;
 vector<Ptr> original,anchor;
 vector<pair<int,int>> rolled;
 bool building=true;
 int wrong=4,shove=32,radius=6,share=6,phase=0;
 int stretches=0,gains=0;
 int mode=0,protect=0;
 int attempts=0,accepted=0,wire=0,viaExtra=0,pressure=0,importance=1,recursive=0,active=-1;
 vector<int> estimate=vector<int>(V,4);
 SkeletonBuilder(int seed,Worker& worker):repairWorker(worker),rng(seed),locked(V),denied(V),removed(V),sub(V),original(N){}
 vector<int> guide;
 int dirPlan[6]{},surface=0,access=0;
 bool drawTracks=false;
 vector<array<int,2>> trackNoise=vector<array<int,2>>(L*max(W,H));
 vector<int> stemOwner=vector<int>(V,-1),stemLoad=vector<int>(V);
 int value(int v)const{return building && stemOwner[v]==a.owner[v]?max(a.load[v],stemLoad[v]):a.load[v];}
 int layerCost(int z,int dir) const {
   return ld[z]*8+wire+(accessLayer(z) || dirPlan[z]==dir?0:wrong)+((z==0 || z==L-1)?surface:0);
 }
 void prepareGuide();
 int rnd(int n){++workClock.units;return rng()%n;}
 void save(int n);
 vector<int> edgeStamp=vector<int>(V);
 int edgeEpoch=0;
 void replace(int n,Edges edges);
 void rollback(){
   for(int n:modified)a.remove(n);
   for(int n:modified)if(original[n])a.put(n,original[n]);
   for(int n:modified)original[n].reset();modified.clear();
 }
 void forget(){if(!modified.empty())tlog(6,a.score,modified.size());for(int n:modified)original[n].reset();modified.clear();}
 vector<int> gates=vector<int>(V,-1);
 vector<vector<int>> gateRoutes=vector<vector<int>>(N);
 const vector<int>* provisional=nullptr;
 bool excluded(int v,int n)const;
 // Search from the retained tree to a sink or the head of a detached subtree.
 bool attachPath(int n,int target,int weight,bool cross,vector<int>&path);
 // Move a fork together with short pieces of its incident chains. The parent
 // endpoint, all child endpoints and the rest of the donor tree stay fixed.
 bool moveFork(int f,int m);
 bool movable(int v)const{return pin[v]<0 && a.parent[v]>=0 && a.child[v]>=1;}
 // Replace a short interior chain around one crossing, retaining its endpoints.
 vector<int> inflight=vector<int>(N);
 bool displace(int c,int m,int recursion=0,int protectedNet=-1);
 // The cutoff vertex stays the root of its downstream subtree. Its old chain
 // up to the nearest fork/pin can be reclaimed when choosing a new attachment.
 bool branch(int n,int target,bool cross,int retries,bool improve);
 vector<int> altParent=vector<int>(V);
 int waypoint(int n,Waypoint g);
 // For a fixed binary sink partition, embed its forks on the actual 3D
 // routing grid. Each distance transform solves one group's shared stem.
 // The physical delay is multiplied by that group's downstream sink count.
 vector<vector<int>> gd,gp;
 vector<int> zone=vector<int>(V),local=vector<int>(V),unionMask=vector<int>(V);
 int zoneId=0;
 bool steerCore=false;
 bool embed(int n,int id,bool soft);
 void prune(int n){
   Edges e;for(auto entry:a.trees[n]->edges)if(a.load[entry.first] || entry.second<0)e.push_back(entry);
   if(e.size()!=a.trees[n]->edges.size())replace(n,move(e));
 }
 struct Forecast{int n,t,cost;vector<int> path;int physical=0;};
 Forecast forecast(int n,int t);
 // Each tree nominates an exposed driver-to-terminal arm. A high estimate
 // of shareable distance reduces the value of reserving the whole arm.
 int geom=1,boxWeight=0,viaWeight=0,sideWeight=0;
 int spatialFee(int n,int u,int v,int k,int prev)const;
 void planArms();
 int gateCount=0;
 // Plan compatible leaf attachments in one batch, while the remaining
 // twigs are still uncommitted. Only the chosen disjoint paths are installed.
 struct TwigJob { int n,t,subStamp,removedStamp,banStamp; vector<int> path; uint64_t pops=0; };
 void batchTwigs(const vector<int>& order,vector<TwigJob>& jobs);
 void packTwigs(const vector<int>&order,const vector<Ptr>&skeleton,int id,double limit,int wave);
 bool stagedFinish=false,forcePilot=false;
 Scaffold *capture=nullptr;
 const Scaffold *replay=nullptr;
 vector<const Scaffold*> donors;
 // Complete a disposable copy using disjoint paths. Its score measures what
 // can fit simultaneously, and its paths remain candidate choices on replay.
 int scout(Scaffold &out,const vector<double> &rank,int id);
 int forecastScaffold();
 // Buy an early route only if it saves delay against a disjoint pilot.
 // Price every moved trunk at its original downstream exit loads. A missing
 // exit invalidates the offer, so all outstanding twigs retain their ports.
 bool construct(int id,double limit);
};

struct ConstructionCounters {
    atomic<int> coalescedTrials{},coalescedWins{},coalescedInterior{},coalescedGain{};
};
extern ConstructionCounters* constructionCounters;

} // namespace routing
