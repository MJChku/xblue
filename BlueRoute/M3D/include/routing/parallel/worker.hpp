// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include <memory_resource>
#include "routing/config/config.hpp"
#include "routing/core/math.hpp"
#include "routing/core/types.hpp"
#include "routing/parallel/leases.hpp"
#include "routing/refine/exchange_policy.hpp"
#include "routing/schedule/trace.hpp"
#include "routing/search/cut.hpp"
#include "routing/search/repair_wave.hpp"

namespace routing {

struct Worker;

struct DirectedPush;
struct CorridorCompactor;

struct ProjectedBid {int n,gain;Ptr target;};

struct Worker {
 shared_ptr<DirectedPush> compactionEngine;
 shared_ptr<CorridorCompactor> freshCompactor;
 vector<vector<Ptr>> archive;
 vector<Ptr> crossoverMiddle;
 int recombinations=0;
 PackedWave wave;
 RepairWave repairWave;
 struct BoundedCell { unsigned seen=0; int cost=0,parent=-1; };
 vector<BoundedCell> boundedCells;
 unsigned boundedEpoch=0;
 bool boundedPath(int net,const Edges& sources,int target,int ceiling,int rotation);


 vector<ProjectedBid> bids;long long bidCalls=0,bidFits=0,bidSaved=0;

 Layout a;
 Search q;
 mt19937 rng;
 vector<int> locked,denied,removed,sub;
 int lseq=0,bseq=0,rseq=0,sseq=0;
 vector<int> modified;
 vector<double> promotion=vector<double>(N,1.0);
 vector<Ptr> original;
 bool building=true;
 int wrong=4,shove=32,radius=6,share=6,phase=0;
 int attempts=0,accepted=0,wire=0,viaExtra=0,pressure=0,importance=1,recursive=0,active=-1;
 vector<int> estimate=vector<int>(V,4);
 Worker(int seed):rng(seed),locked(V),denied(V),removed(V),sub(V),original(N){}
 vector<int> guide;
 int dirPlan[6]{},surface=0,access=0;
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
 void forget(){if(!modified.empty())tlog(0,a.score,modified.size());for(int n:modified)original[n].reset();modified.clear();}
 bool excluded(int v,int n)const{
   return (pin[v]>=0 && pin[v]!=n) || (building && shaft[v]>=0 && shaft[v]!=n && pin[v]<0 && a.owner[v]<0 && (a.owner[v%WH+(pz[v]<L/2?0:L-1)*WH]<0 || pin[v%WH+(pz[v]<L/2?0:L-1)*WH]==shaft[v]));
 }
 // Search from the retained tree to a sink or the head of a detached subtree.
 struct BranchCell {
   int parent=-1,extra=0,discount=0,occupied=-1;
 };
 struct BranchWave {
   vector<BranchCell> cell;
   vector<int64_t> label;
   int64_t base=INT64_MAX;
   TicketBuckets queue;
   vector<array<int,6>> layerSteps;
   void reset(int size){
     constexpr int64_t band=INT64_C(1)<<32;
     if(cell.empty()){cell.resize(size);label.assign(size,INT64_MAX);}
     if(base<band){fill(label.begin(),label.end(),INT64_MAX);base=INT64_MAX;}
     base-=band;queue.reset(0);
   }
   void push(int v,int parent,int g,int h){
     cell[v].parent=parent;label[v]=base+1+g;queue.push(v,g+h);
   }
   int pop(){
     int v;do{v=queue.pop();}while(v>=0 && label[v]==base);
     return v;
   }
#ifdef __AVX2__
   unsigned candidates(int u,int stride,int plane,int64_t dx,int64_t dy,int64_t dz)const{
     auto *v=label.data()+u;
     auto xy=_mm256_set_epi64x(v[stride],v[-stride],v[1],v[-1]);
     auto z=_mm_set_epi64x(v[plane],v[-plane]);
     xy=_mm256_cmpgt_epi64(xy,_mm256_set_epi64x(dy,dy,dx,dx));
     z=_mm_cmpgt_epi64(z,_mm_set1_epi64x(dz));
     return _mm256_movemask_pd(_mm256_castsi256_pd(xy)) | (_mm_movemask_pd(_mm_castsi128_pd(z))<<4);
   }
#endif
 } branchWave;
 template<bool CROSS,bool PIN,bool METER=false,bool EXTENDED=false,class Grid>
 bool packedAttach(const Grid& g,int n,int target,int weight,vector<int> &path){
   auto &b=branchWave;b.reset(g.size);
   const int goal=g.index[target],root=nets[n].root;
   const int cap=(a.owner[target]==n && share==8)?8*a.depth[target]+32+(jitter+(EXTENDED?4*bias:0))*(8+abs(px[target]-px[root])+abs(py[target]-py[root])):100000000;
   const unsigned short *pinDist=nullptr;
   if constexpr(PIN)pinDist=g.lowerTo[target].data();
   const int* translated=METER && !PIN && !atlas.origin.empty()?atlas.origin[target]:nullptr;
   auto h=[&](int v,int cell){
     if constexpr(METER && !PIN){if(translated)return 8*translated[atlas.offset[v]];}
     return 8*(PIN?int(pinDist[cell]):lower(v,target));
   };
   // x and the positive divisor are signed 32-bit. Rounding 2^64/weight
   // up changes x/weight by less than 1/weight, so its floor is exact.
   uint64_t reciprocal=weight==1?0:UINT64_MAX/unsigned(weight)+1;
   auto divide=[&](int x){
     if(weight==1)return x;
     if(x<0)return x/weight;
     return int((__uint128_t(unsigned(x))*reciprocal)>>64);
   };
   b.queue.reserveBatch(a.trees[n]->edges.size());
   for(auto [v,p]:a.trees[n]->edges)if(sub[v]!=sseq && removed[v]!=rseq){
     int cell=g.index[v];b.cell[cell].occupied=a.owner[v];b.cell[cell].extra=b.cell[cell].discount=0;
     b.push(cell,-1,share*a.depth[v],h(v,cell));b.label[cell]=b.base+1;
   }
   int dir[6],axis[6];for(int j=0;j<6;j++){dir[j]=g.dir[j+rotation];axis[j]=((j+rotation)%6)/2;}
   auto &layerSteps=b.layerSteps;layerSteps.resize(L);
   for(int z=0;z<L;++z){
     int step[3]={8*ld[z]+(((z+phase)%2)!=0?wrong:0),8*ld[z]+(((z+phase)%2)!=1?wrong:0),8*via};
     if constexpr(EXTENDED){
       int planar=thermalLayer*(ld[z]-ld[L/2]);step[0]+=planar;step[1]+=planar;step[2]+=thermalLayer/2;
     }
     for(int j=0;j<6;++j)layerSteps[z][j]=step[axis[j]];
   }
   for(;;){
     // The large-grid search replaces Search::pop, which charges one unit
     // for a returned site or for the final empty call.
     if constexpr(METER) ++workClock.units;
     int u=b.pop();if(u<0)break;
     if(b.queue.low>cap)return false;
     if(u==goal){path.clear();for(int c=u;c>=0;c=b.cell[c].parent)path.push_back(g.original[c]);reverse(path.begin(),path.end());return true;}
     auto &cu=b.cell[u];int from=g.original[u],z=g.layer[u];
     // Every ticket for u uses the same h. A decrease always inserts its
     // lower key before the stale ticket can pop, so low-h is the live g.
     int base=b.queue.low-h(from,u);b.label[u]=b.base;
     const auto& step=layerSteps[z];
     b.queue.reserveBatch(6);
     int64_t start=b.base+1+base;
#ifdef __AVX2__
     int xdir=(6-rotation)%6,ydir=(8-rotation)%6,zdir=(10-rotation)%6;
     unsigned mask=b.candidates(u,g.stride,g.plane,start+step[xdir],start+step[ydir],start+step[zdir]);
     mask=((mask|(mask<<6))>>rotation)&63;
     while(mask){
       int j=__builtin_ctz(mask);mask&=mask-1;
#else
     for(int j=0;j<6;++j){
#endif
       int v=u+dir[j];auto &c=b.cell[v];
#ifndef __AVX2__
       if(start+step[j]>=b.label[v])continue;
#endif
       int site=g.original[v];
       if(b.label[v]>b.base+UINT32_MAX){
         b.label[v]=b.base;c.discount=0;c.extra=0;
         if(site<0 || denied[site]==bseq || (pin[site]>=0 && pin[site]!=n))continue;
         if constexpr(EXTENDED){
           if(kickCenter>=0 && site!=target && pin[site]<0 && pz[site]==pz[kickCenter] &&
              abs(px[site]-px[kickCenter])<=kickRadius && abs(py[site]-py[kickCenter])<=kickRadius)continue;
         }
         int m=c.occupied=a.owner[site];
         if(m==n && site!=target && removed[site]!=rseq)continue;
         if(m>=0 && m!=n){
           if(!CROSS || (!a.interior(site) && (!joint || pin[site]>=0)))continue;
           int unit=shove*(2+estimate[site])/8;
           int extra=joint && !a.interior(site)?24:0;
           c.extra=1+divide((unit+extra)*a.load[site]);
           if(joint)c.discount=c.extra-(1+divide((unit/3+extra)*a.load[site]));
         }
         if(jitter){unsigned k=unsigned(site)*2654435761u^noise;k=(k^(k>>16))*2246822519u;c.extra+=int(k>>28)*jitter/8;}
         if constexpr(EXTENDED){if(shadowFee && shadow[site]==shadowEpoch)c.extra+=shadowFee;}
         b.label[v]=b.base+1+1000000000;
       }
       int d=base+step[j];
       if(d>=1000000000)continue;
       if constexpr(EXTENDED){if(bias)d+=divide(bias*(axis[j]==2?6:gridTables.planarSpace[site][axis[j]]));}
       d+=c.extra;
       if(CROSS && c.discount && cu.occupied==c.occupied && (a.parent[from]==site || a.parent[site]==from))d-=c.discount;
       if(b.base+1+d<b.label[v])b.push(v,u,d,h(site,v));
     }
   }
   return false;
 }
 bool attachPlain(int n,int target,int weight,bool cross,vector<int>&path);
 bool attachPath(int n,int target,int weight,bool cross,vector<int>&path);
 // Replace a short interior chain around one crossing, retaining its endpoints.
 vector<int> guardNet=vector<int>(N);int guardEpoch=0;bool guardOn=false;
 bool displace(int c,int m,int recursion=0,int protectedNet=-1);
 // Clear the proposed branch in one transaction. Grow only along the
 // intersected trees; fix every pin and the upstream/downstream ports of
 // each local repair. Reconnect the more heavily loaded ports first.
 int kickCenter=-1,kickRadius=0;
 int bias=0;
 int energy() const {return a.score*8+bias*a.space;}
 int jitter=0,rotation=0, secondOrder=0; unsigned noise=0;
 int threshold=-1, joint=0, jointRuns=0,jointClears=0;
 vector<int> waveMark=vector<int>(V),region=vector<int>(V),routeDepth=vector<int>(V);
 int waveEpoch=0;
 vector<int> waveSize=vector<int>(N);
 struct Repair {
   int net,first,head,witness=-1,x0,x1,y0,y1;
   vector<int> tails;
   Edges edges;
 };
 vector<int> corridorWave,corridorOwners,corridorPending,corridorOrder;
 int clearCorridor(int n,const vector<int>&path);
 // The cutoff vertex stays the root of its downstream subtree. Its old chain
 // up to the nearest fork/pin can be reclaimed when choosing a new attachment.
 void forbidCrossing(int v){
   denied[v]=bseq;int m=a.owner[v];if(m<0 || building)return;
   int t=v,k=v,length=rnd(6);
   for(int i=0;i<length;i++){
     if(a.interior(t)){t=a.parent[t];denied[t]=bseq;}
     if(a.interior(k)){k=a.kid[k];denied[k]=bseq;}
   }
 }
 bool branch(int n,int target,bool cross,int retries,bool improve);
 void evaluateShoves();
 int waypoint(int n,Waypoint g);
 void prune(int n){
   Edges e;for(auto entry:a.trees[n]->edges)if(a.load[entry.first] || entry.second<0)e.push_back(entry);
   if(e.size()!=a.trees[n]->edges.size())replace(n,move(e));
 }
 // Rebuild just the selected net. A transaction retains the earliest version
 // of every collateral chain owner across all sink insertions.
 bool rebuild(int n,bool cross);
 // Repack several portions of wiring in a box. Every pin, fork, chain
 // endpoint and wire outside the selected segments remains an obstacle.
 struct Segment {
   int net, head, tail, weight, cost;
   vector<int> inside, route;
 };
 vector<int> segmentId=vector<int>(V,-1);
 int windowAttempts=0,windowWins=0;
 bool repack(int center);
 // Optimize a two-dimensional strip of the grid. Across each cut the state
 // selects the ordered tracks for the old crossing edges. At each column a
 // vertical chain must connect its input port to all weighted output ports.
 // Pins and all edges leaving the strip pin their ports to existing tracks.
 struct Port {int side,slot,weight;}; // side 0=fixed, 1=left cut, 2=right cut
 struct ColumnChain {
   int net,base,lo,hi,entryParent;
   Port input;
   vector<Port> out;
 };
 struct Tracks { array<int,8> at{}; int cost=0,prev=-1; };
 int stripCount=0,stripWins=0;
 bool strip(int center,int along,int across,int length,bool ties=false);
 // Reverse the order of a shove: make the selected net's old track available,
 // fit adjacent stretches into it, then reconnect the selected net last.
 // A collateral net always retains a fixed edge outside its edited stretch.
 vector<int> vacant=vector<int>(V);
 int vacancyEpoch=0,vacancyTries=0,vacancyWins=0;
 bool fitChain(int m,int v,int allowance);
 bool vacancyMove(int n);
 // Choose a complete tree for the active net before displacing anyone.
 // The first branch cannot consume a detour needed to legalize a later one.
 vector<int> virtualMark=vector<int>(V),virtualDepth=vector<int>(V);
 int virtualEpoch=0,bundledTries=0,bundledWins=0;
 bool bundle(int n);
 // Bounded conflict-based search on a handful of fixed-port stretches. Each
 // node is a set of vertex exclusions, with independent shortest paths giving
 // a lower bound. A collision branches on which wire gives up that vertex.
 int pairCalls=0,pairWins=0,searchNodes=0;
 struct JointPath {vector<int> inside;int cost;};
 struct Choice {
   vector<shared_ptr<JointPath>> routes;
   vector<pair<int,int>> bans;
   int cost;
 };
 vector<int> usedBy=vector<int>(V),useStamp=vector<int>(V);
 int useEpoch=0;
 bool pairSearch(int n,int center);
 // Contract each via chain into a column. Given the input layer of a
 // column, every outgoing branch chooses a layer for its planar edge.
 // Its load determines both the horizontal and vertical path-delay terms.
 struct Arc3 {int dest,weight,dir;array<int,6> choice;};
 struct Stack {
   int xy,up,oldLo,oldHi,minZ,maxZ,in;
   vector<int> sinks;
   vector<Arc3> arcs;
   array<int,6> cost;
 };
 vector<int> stackOf=vector<int>(V),lastStack=vector<int>(WH,-1);
 int layerTries=0,layerWins=0;
 bool relayer(int n);
 // Connected pieces of a routed tree induced by the window. Each has one
 // upstream port, with positive exit weights for all local sinks and remote
 // sink subtrees. A shortest-path tree minimizes its exact contribution for
 // any fixed set of obstacles, even if its internal branching points move.
 struct BoxRoute { Edges edges; int cost=0; };
 struct BoxPiece {
   int net, root, parent;
   vector<pair<int,int>> exits;
   BoxRoute old;
   int bound=0;
 };
 int pickAnchor(int n,int seed,int side);
 int clearanceCalls=0,clearanceHits=0;
 int clearanceRate=config.BOXCLEAR,clearanceSide=config.CLEARSIDE,clearanceEffort=config.CLEAREFFORT;
 int boxCalls=0,boxWins=0,boxGain=0,boxJoint=0;
 vector<int> overlayLoad=vector<int>(V),overlayDepth=vector<int>(V);
 vector<int> proposalStamp=vector<int>(V),proposalParent=vector<int>(V),proposalDepth=vector<int>(V);
 int proposalEpoch=0;
 // Stage a complete local patch and check its predicted delay before touching
 // occupancy. Boundary edits can concatenate edges out of parent-first order.
 bool validPatch(const vector<int>&owners,vector<Edges>&trees,int expected);
 // Rebuild window interiors subject to fixed entry and exit ports. Paths in
 // the proposal are mutually disjoint. A dependency cut selects pieces that
 // can coexist with the unreplaced old paths, with a randomized credit for
 // changing geometry. Acceptance of the resulting layout uses physical delay.
 vector<int> windowOwners;
 int credit=8;
 vector<int> teacher=vector<int>(V,-1);
 int tutorFee=0;
 vector<int> shadow=vector<int>(V);
 int forcedAnchor=-1;
 int shadowEpoch=0,shadowFee=0,thermalLayer=0;
 long long groupsTried=0,groupsFit=0,leadFit=0;
 // Clear part of the cheapest candidate branch before seating it. The shadow
 // lasts one proposal only. Other trees keep their pins and downstream
 // subtrees and can choose another attachment around the reserved passage.
 bool corridorGroup(int x,int y,int side,double temperature);

 bool annealWindow(vector<BoxPiece>& pieces,const vector<int>& vertex,const vector<int>& originalPiece,
                   const vector<int>& port,int x0,int y0,int width,int height,int stride,int plane);
 bool solveBox(int anchor,int side,int effort,int clearing=-1,Edges *overlay=nullptr,int startX=-1,int startY=-1,bool largeMove=false);
 struct SlicePiece {
   int net,original,external,oldMask=0;
   Port head;
   vector<Port> out;
 };
 struct MicroChoice { int allowed,root,used,score; };
 int channelCalls=0,channelWins=0,channelGain=0;
 bool channel(int center,int length,int nodes);
 // Legalize overlapping proposals in small boxes. The active tree is still
 // separate from the layout, so its path can bend along with the displaced
 // components. Every outside edge and every port on both trees stays fixed.
 int softBoxes=0,softTries=0,softCalls=0;
 int clearSoft(int n,Edges &proposal,vector<int>&path);
 // Restrict an active tree search to corridors actually discovered during
 // this run. The other nets keep their fixed-port stretches. The proposed
 // tree and all local repairs are scored as one transaction.
 vector<int> tube=vector<int>(V),oldWire=vector<int>(V);
 int tubeEpoch=0,donorCalls=0,donorWins=0,donorGain=0;
 bool transfer(int n);
 // Contract runs parallel to one axis. Each internal edge perpendicular to
 // that axis has a variable track. A run is the interval spanning its input,
 // its weighted outputs, and its pins. Adjacent intervals on a line retain
 // their order. This restriction is expressed entirely by implications, so
 // the minimum cut optimizes every track of every net in the box together.
 struct CutRun {
   int net,base,lo,hi,entry,parent,input;
   pmr::vector<pair<int,int>> outputs;
 };
 vector<int> cutVar=vector<int>(V,-1);
 int railAxis=-1,railStart=-1,railEnd=-1;
 int cutClearRate=config.CUTCLEAR;
 int cutCalls=0,cutWins=0,cutGain=0;
 bool cutWindow(int anchor,int side,int axis,int clearing=-1);
 bool tryBid(double temp);
 // Extract all sinks simultaneously from the graph of tight shortest-path
 // predecessors. Tie choices favor trunks that can serve several sinks.
 // No occupied foreign vertex is traversed by this seed-polishing pass.
 vector<unsigned long long> sinksBelow=vector<unsigned long long>(V);
 vector<int> visited,denseCost=vector<int>(V);
 bool tightTree(int n,int wireCost,int wrongCost,int zplane);
 void polish(double limit){
   vector<int> order(N);iota(order.begin(),order.end(),0);shuffle(order.begin(),order.end(),rng);
   for(int n:order){
     if(seconds()>limit)break;
     if(tightTree(n,1+rnd(4),rnd(10),phase))forget();
   }
 }
 // Exact free-space approaches from both pins. Only the small box between
 // them may cross other trees. Its fixed-port subproblem then chooses routes
 // for the active net and its blockers jointly before the splice is accepted.
 struct FreeSide {
   vector<int> cost,parent,stamp,nearby;
   int epoch=0;
   FreeSide():cost(V),parent(V),stamp(V),nearby(V){}
 } approach[2];
 int bridgeCalls=0,bridgeWins=0,bridgeGain=0,bridgeJoint=0;
 vector<int> bridgeMark=vector<int>(V),bridgeIndex=vector<int>(V);
 int bridgeEpoch=0;

 // Jointly assign layers to fixed XY pieces around a proposed shortcut.
 // Each horizontal edge has a layer variable. A vertical run spans its
 // incoming edge, outgoing edges and pins. Keeping two runs apart is the
 // disjunction "all ports of A below all of B" or its reverse.
 struct ColumnPiece {
   int net,xy,entry,parent,input,lo,hi;
   vector<pair<int,int>> exits;
   vector<int> ports;
 };
 vector<int> columnStamp=vector<int>(WH),pieceStamp=vector<int>(V);
 vector<int> activePiece=vector<int>(V),foreignPiece=vector<int>(V);
 int columnEpoch=0,elevCalls=0,elevWins=0,elevGain=0;
 vector<int> promotePort=vector<int>(V,-1);
 vector<int> promoteSlice;
 int promotionCalls=0,promotionWins=0,promotionGain=0;
 bool assignLayers(int n,const Edges &path,int pad,int allowedIncrease);
 // Connect a free approach from each terminal with one long inner track.
 // The approach searches certify that all foreign occupancy is on the
 // selected straight span, where fixed-port stretches can be moved together.
 struct Section{int n;vector<int> path;};
 struct Detour{int section,delta;vector<int> path,freed;};
 vector<Section> sections;vector<Detour> detours;vector<Ptr> originalMap;
 vector<vector<int>> clearing;
 vector<int> inOld=vector<int>(V),inNew=vector<int>(V),onTarget=vector<int>(V),usedNew=vector<int>(V);
 int markOld=0,markNew=0,targetEpoch=0,makeCalls=0,freedCells=0,proofWins=0,proofGain=0;
 void makeWitnesses();
 bool useWitnesses(int n);
 int railCalls=0,railWins=0,railGain=0;

 bool finishSkeleton(int id,double limit);
 // A vertex group is one connected piece of a net along the movement axis.
 // Its occupied interval has to span the input and all output ports.
 struct SlidePort {int at,id,weight;};
 struct SlideGroup {
   int n,base,lo,hi,entry,parent;
   SlidePort input;
   pmr::vector<SlidePort> out;
 };
 vector<int> groupStamp=vector<int>(V),groupID=vector<int>(V),edgeID=vector<int>(V);
 int slideEpoch=0,slideCalls=0,slideWins=0,slideGain=0;
 bool slide(int center,int axis,int sign,int side);

 // A small crossing toll is used only to identify an aspirational path and
 // its owners. All low-level and high-level CBS costs are physical delay.
 // Enumerate one- and two-vertex gaps between free paths from both ends.
 // Each candidate group has a specific strictly shorter connection it can open.
 vector<int> frontierGroup(int n);
 vector<int> selectGroup(int n);

 using GroupRoutes=array<Ptr,5>;
 vector<int> groupIndex=vector<int>(N,-1),groupBan=vector<int>(V),groupTree=vector<int>(V),groupDepth=vector<int>(V);
 int banStamp=0,treeStamp=0;
 // A failed unrestricted-prefix group search proves a delay lower bound:
 // with static physical costs each sink attaches by a shortest root path.
 // Any route of total <= cap can use v only if at least one sink t satisfies
 // LB(root,v)+LB(v,t)+sum_{s!=t} LB(root,s) <= cap.
 struct Failure {int cap=-1;vector<pair<int,uint32_t>> blocked;};
 vector<array<Failure,2>> failures=vector<array<Failure,2>>(N);
 vector<unsigned char> nextFailure=vector<unsigned char>(N);
 bool stillBlocked(int n,int cap)const;
 void rememberFailure(int n,int cap);
 Ptr groupRoute(int n,const vector<int> &bans,const GroupRoutes &obstacles,int cap,Ptr previous={});

 struct GroupNode {
   GroupRoutes routes{};
   array<vector<int>,5> bans;
   int sum=0,conflicts=0,first=-1,left=-1,right=-1;
 };
 vector<int> conflictStamp=vector<int>(V),conflictOwner=vector<int>(V);
 int conflictEpoch=0;
 void inspectGroup(GroupNode &node,int size);
 // Combine whole legal single-net alternatives. With at most five nets this
 // also gives a feasible incumbent when CBS reaches its expansion budget.
 struct MenuChoice {
   Ptr tree;
   array<unsigned,5> clash{};
 };
 vector<unsigned> menuMask=vector<unsigned>(V);
 struct Menu {
   array<vector<MenuChoice>,5> options;
   int size;
   Worker &worker;
   Menu(int count,Worker &w):size(count),worker(w){}
   void add(int id,Ptr tree){
     auto &list=options[id];
     if(list.size()==12)return;
     for(auto &e:list)if(e.tree.get()==tree.get() ||
        (e.tree->score==tree->score && e.tree->edges==tree->edges))return;
     unsigned bit=1u<<list.size();
     MenuChoice item{tree,{}};
     for(auto [v,p]:tree->edges)worker.menuMask[v]=1;
     for(int j=0;j<size;j++)if(j!=id){
       for(size_t k=0;k<options[j].size();k++){
         auto &other=options[j][k];
         bool blocked=false;
         for(auto [v,p]:other.tree->edges)if(worker.menuMask[v]){blocked=true;break;}
         if(blocked){item.clash[j]|=1u<<k;other.clash[id]|=bit;}
       }
     }
     for(auto [v,p]:tree->edges)worker.menuMask[v]=0;
     list.push_back(move(item));
   }
   void combine(int i,int spent,array<unsigned,5> forbidden,GroupRoutes &partial,
                int &best,GroupRoutes &winner){
     if(i==size){best=spent;winner=partial;return;}
     int bound=spent;
     for(int j=i;j<size;j++){
       int cheap=10000000;
       for(size_t k=0;k<options[j].size();k++)if(!(forbidden[j]&(1u<<k)))
         cheap=min(cheap,options[j][k].tree->score);
       bound+=cheap;
     }
     if(bound>=best)return;
     for(size_t k=0;k<options[i].size();k++){
       if(forbidden[i]&(1u<<k))continue;
       const auto &pick=options[i][k];
       auto next=forbidden;
       for(int j=i+1;j<size;j++)next[j]|=pick.clash[j];
       partial[i]=pick.tree;
       if(spent+pick.tree->score<best)combine(i+1,spent+pick.tree->score,next,partial,best,winner);
     }
   }
 };
 // Search the union of in-run tree footprints plus a small halo. The set
 // only proposes blockers. CBS still runs on the full physical graph.
 vector<vector<Ptr>> recent=vector<vector<Ptr>>(N);
 Ptr corridorPlan(int n);
 void remember(int n,Ptr t){
   auto &list=recent[n];
   for(auto &other:list)if(other->score==t->score && other->space==t->space)return;
   if(list.size()<8)list.push_back(t);
   else list[rnd(list.size())]=t;
 }
 bool catalogGroup(int n,double deadline);
 // Find a shorter root connection that traverses at most four other owners.
 // Crossing the same owner along a long track consumes only one group slot.
 // Dominance and the per-vertex beam bound the group discovery work.
 struct OwnerState {
   array<int,4> owners{};
   int v=-1,g=0,count=0;
   bool live=true;
   bool contains(int m)const{
     for(int i=0;i<count;i++)if(owners[i]==m)return true;
     return false;
   }
 };
 vector<OwnerState> states;
 vector<array<int,4>> alternatives=vector<array<int,4>>(V);
 vector<int> altStamp=vector<int>(V);
 vector<vector<int>> ownerQueue;
 int altEpoch=0;
 vector<int> ownerGroup(int n);
 double groupDeadline=0;
 // Two pin-rooted distance maps meet at a blocked vertex. Their sum is the
 // physical delay achievable if that particular crossing is made available.
 // Keep its approach and exit clear while finding a legal alternative for
 // the owner, then give all remaining cells back to the ordinary shortest-
 // path router. Both owners are priced at their complete sink-weighted delay.
 struct Approach{int tag=0,d=0,from=-1;};
 vector<Approach> rimA=vector<Approach>(exchangeEnabled?V:0),rimB=vector<Approach>(exchangeEnabled?V:0);
 vector<int> frontierA,frontierB;
 int probeStamp=0;
 void traceFront(int n,int start,int target,int cap,vector<Approach>&rim,vector<int>&front);
 // Route a displaced owner with a small, fresh toll for entering another
 // occupied track. A long run beside a single tree nominates one additional
 // owner. Pins and the agreed replacement trees are always hard obstacles.
 Ptr relayTree(int n,GroupRoutes const& fixed,int cap,int toll,bool fast=false);
 vector<int> relayOwners,releaseFrom=vector<int>(exchangeEnabled?V:0);
 GroupRoutes relayFixed{};
 int relayNodes=0,exchangeSlack=0;
 bool settleRelay(int idx,int credit,double deadline,bool fast=false);
 bool exchangeTrack(int n,double deadline,bool fast=false);

 // Store a sampled shortcut, never its owners. After layout changes we read
 // ownership again before following an arc. Pins are always hard obstacles.
 struct Shortcut { Ptr original; vector<int> cells; };
 vector<Shortcut> shortcuts=vector<Shortcut>(cycleEnabled?N:0);
 vector<int> cycleBlockers(int n);
 bool cycleRoute(int start,double deadline);

 bool groupSearch(int n,double deadline);
 bool pathGroup(int n,const vector<int> &path){
   vector<int> ids{n};
   for(int v:path){
     int m=a.owner[v];
     if(m<0 || find(ids.begin(),ids.end(),m)!=ids.end())continue;
     if(ids.size()==5)return false;
     ids.push_back(m);
   }
   return solveGroup(ids,groupDeadline);
 }
 // Branches of a multi-sink net do not have to take priority together.
 // Place one sink at a time, seeding the search with exact distances on its
 // partial tree. All occupied vertices outside this group stay fixed.
 vector<int> partialOwner=vector<int>(V),partialStamp=vector<int>(V),partialDepth=vector<int>(V);
 int partialEpoch=0;
 bool interleave(const vector<int> &ids,const GroupNode &base,int cap,GroupNode &result);
 bool localChange(int n,const Ptr &trial);
 bool solveGroup(const vector<int> &ids,double deadline,Ptr proposal={});

};

} // namespace routing
