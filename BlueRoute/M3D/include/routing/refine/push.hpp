// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/core/types.hpp"
#include "routing/parallel/worker.hpp"

namespace routing {

// Each perpendicular tree edge is a movable port shared by its two endpoint
// columns. The ports and pins on an axial tree segment define a closed interval.
// Raising the rear of an interval past a requested cell pushes its ports and
// recursively raises the rear of every interval the enlarged front overlaps.
struct PushStats {
 long long attempts=0,steps=0,closed=0,wins=0,levelSum=0,widthSum=0;
 long long portUpdates=0,acceptedSteps=0,acceptedBundles=0,acceptedDepth=0,acceptedWidth=0,cuts=0,cutWins=0,zipT=0,zipA=0,zipU=0,exTry=0,exWin=0,exN=0,exGain=0,wTry=0,wFit=0,wBoard=0,wShifts=0,forest=0,forestWin=0,spTry=0,spWin=0,spGain=0,spPeak=0; int maxLevel=0,maxWidth=0; long long traceCount=0,traceLevel=0,traceWidth=0,tracePorts=0; int traceMaxD=0,traceMaxW=0;
 void add(const PushStats &s){
   portUpdates+=s.portUpdates;acceptedSteps+=s.acceptedSteps;acceptedBundles+=s.acceptedBundles;acceptedDepth+=s.acceptedDepth;acceptedWidth+=s.acceptedWidth;traceCount+=s.traceCount;traceLevel+=s.traceLevel;traceWidth+=s.traceWidth;tracePorts+=s.tracePorts;traceMaxD=max(traceMaxD,s.traceMaxD);traceMaxW=max(traceMaxW,s.traceMaxW);spTry+=s.spTry;spWin+=s.spWin;spGain+=s.spGain;spPeak=max(spPeak,s.spPeak);forest+=s.forest;forestWin+=s.forestWin;wTry+=s.wTry;wFit+=s.wFit;wBoard+=s.wBoard;wShifts+=s.wShifts;exTry+=s.exTry;exWin+=s.exWin;exN+=s.exN;exGain+=s.exGain;zipT+=s.zipT;zipA+=s.zipA;zipU+=s.zipU;cuts+=s.cuts;cutWins+=s.cutWins;attempts+=s.attempts;steps+=s.steps;closed+=s.closed;wins+=s.wins;
   levelSum+=s.levelSum;widthSum+=s.widthSum;
   maxLevel=max(maxLevel,s.maxLevel);maxWidth=max(maxWidth,s.maxWidth);
 }
};

struct LiftTotals {
 long long tries=0,wins=0,gain=0,blocked=0,pushed=0,maxWidth=0;
 void add(const LiftTotals &o){tries+=o.tries;wins+=o.wins;gain+=o.gain;blocked+=o.blocked;pushed+=o.pushed;maxWidth=max(maxWidth,o.maxWidth);}
};

struct DirectedPush {
 Worker &w; Layout &a;
 static constexpr int vacant=-1;
 struct Port { int child,old,at,group[2]; };
 struct Group { int net,base,lo,hi,entry,up,input; vector<pair<int,int>> ports; };
 struct Axis {
   vector<Group> group;
   vector<Port> port;
   vector<int> site,edge;
   vector<vector<int>> netGroups,netPorts;
   vector<int> freeG,freeP;
   int stride,size;
 };
 Axis axes[3];
 vector<Ptr> cached;
 vector<int> pathMark,dropMark,groupMark,front,back,level,portMark;
 vector<int> touched,ports,queue,netsTouched;
 vector<int> netTag;
 int epoch=0,scan=0,area,axis,sign,seed;
 Axis *ax=nullptr;
 PushStats stats;
 vector<int> old,route;
 vector<int> editTag=vector<int>(V),editNet=vector<int>(V),editParent=vector<int>(V);
 vector<int> checkQueue;
 int loV,hiV,rigid=0,extent=0;
 vector<int> requestPorts,requestLevels;
 const vector<int> *landings;
 DirectedPush(Worker &worker,const vector<int> *land=nullptr):landings(land),w(worker),a(w.a),cached(N),pathMark(V),dropMark(V),
 groupMark(V),front(V),back(V),level(V),portMark(V),netTag(N),area(config.PUSHAREA){
   for(int i=0;i<3;i++){
     auto &x=axes[i];x.stride=i==0?1:i==1?W:WH;x.size=i==0?W:i==1?H:L;
     x.site.assign(V,-1);x.edge.assign(V,-1);x.netGroups.resize(N);x.netPorts.resize(N);
   }
   refresh();
 }
 int coord(int v,int i)const{return i==0?px[v]:i==1?py[v]:pz[v];}
 void clearNet(int n);
 void buildNet(int n);
 void refresh(){
   ++forceVersion;vector<int> diff;
   for(int n=0;n<N;n++)if(cached[n]!=a.trees[n]){diff.push_back(n);clearNet(n);}
   for(int n:diff){if(a.trees[n])buildNet(n);else cached[n].reset();}
 }
 int signedPos(int t)const{return sign>0?t:ax->size-1-t;}
 int pos(int id)const{
   if(id<0)return signedPos(-1-id);
   return portMark[id]==epoch?ax->port[id].at:signedPos(ax->port[id].old);
 }
 void touch(int g,int dep){
   if(groupMark[g]==epoch)return;
   groupMark[g]=epoch;auto &s=ax->group[g];level[g]=dep;
   front[g]=signedPos(sign>0?s.hi:s.lo);
   back[g]=-1;touched.push_back(g);
   if(netTag[s.net]!=epoch){netTag[s.net]=epoch;netsTouched.push_back(s.net);}
 }
 int bandLimit=0;
 bool advance(int g,int upto,int dep){
   if(bandLimit && (dep>bandLimit || touched.size()>70))return false;
   if(g<0 || upto>=ax->size || (int)touched.size()>=area)return false;
   touch(g,dep);
   if(back[g]>=upto)return true;
   back[g]=upto;queue.push_back(g);return true;
 }
 bool setPort(int id,int val,int dep);
 bool solve();
 // Sum root-to-port lengths times the number of sinks through each port.
 // The perpendicular contribution changes only when the chosen axis is Z.
 int collateral();
 bool commit(int expected);
 bool walkTo(int v){
   int u=route.back(),dx=px[v]-px[u],dy=py[v]-py[u],dz=pz[v]-pz[u];
   int step=dx?(dx>0?1:-1):dy?(dy>0?W:-W):(dz>0?WH:-WH);
   for(;u!=v;){u+=step;route.push_back(u);}
   return true;
 }
 vector<vector<int>> exposed=vector<vector<int>>(N);
 const vector<int> *patchNets=nullptr;
 int choose();
 // A target backbone fixes XY order. Two directional passes down each
 // column choose the via positions and levels; the push itself only sees
 // the resulting list of demanded vertices.
 vector<int> backbone;
 vector<signed char> origin;
 vector<int> spineMark=vector<int>(WH),spineIndex=vector<int>(WH);
 int spineEpoch=0,rate=0;
 void addXY(int cell){
   if(spineMark[cell]==spineEpoch){
     int j=spineIndex[cell];while((int)backbone.size()>j+1){spineMark[backbone.back()]=0;backbone.pop_back();}
   }else{spineMark[cell]=spineEpoch;spineIndex[cell]=backbone.size();backbone.push_back(cell);}
 }
 void lineXY(int cell){
   int u=backbone.back(),step=px[u]!=px[cell]?(cell>u?1:-1):(cell>u?W:-W);
   while(u!=cell){u+=step;addXY(u);}
 }
 bool layerPlan(int &gain);

 // Translate a connected set of perpendicular edges on one tree. All
 // additional wire in the way is moved by the same interval propagation.
 bool pull();
 // Choose an aspirational monotone polyline between anchors on two prescribed
 // layers. A turn transfers the path vertically at that grid intersection.
 // This target generator never searches for a displaced wire's new route.
 vector<int> mdist,mpar;
 bool monotone(int &gain);

 // Project the requested subtree root onto the retained tree in one signed XY
 // quadrant. The two vertical sweeps per XY position allow arbitrary layer
 // transitions. Only the requesting path is planned, once, before any shove.
 vector<int> field,prevField,cutTag=vector<int>(V);
 bool fanPlan(int &gain);

 int fans=config.FANPCT;
 // Generate a requested path by sweeping along one planar axis. Within each
 // transverse row the path may run either way and change layer. Costs model
 // first contact with a wire separately from following that same stretch.
 vector<int> forceMark=vector<int>(V),forceFee=vector<int>(V),baseCell;
 int forceVersion=1,stripTries=0,stripWins=0;
 int estimateForce(int v);
 bool stripPath(int &gain,int forbid);

 int stripPct=config.STRIPPCT;
 bool proposal(int &gain);
 int settingPull=config.PULLPCT;
 int focus=-1;
 bool partial=false;
 vector<Ptr> saved=vector<Ptr>(N);
 vector<int> savedNets;
 void restoreMixed(){
   if(!savedNets.empty()){
     for(int n:savedNets)a.remove(n);
     for(int n:savedNets){a.put(n,saved[n]);saved[n].reset();}
     savedNets.clear();refresh();
   }
 }
 void markRoute(){
   ++epoch;
   for(size_t i=1;i+1<old.size();i++)dropMark[old[i]]=epoch;
   for(int v:route)pathMark[v]=epoch;
 }
 void mixed(int gain);

 struct Domain {int lo,hi,id;};
 vector<Domain> dom=vector<Domain>(V);
 vector<int> freeTag=vector<int>(V),graphGroupTag=vector<int>(V);
 vector<int> constraintsLo=vector<int>(V),constraintsHi=vector<int>(V);
 vector<int> freeEdges,graphGroups;
 int graphTries=0,graphWins=0;
 // Solve a band of elastic tracks. Absolute threshold labels let a front wire
 // advance several tracks and a rear wire retreat in the same transaction.
 bool isCut=false;
 bool smooth(int n,int gain,bool demand);

 int autorate=config.AUTORATE,targetrate=config.TARGETRATE;
 // A fixed-port stretch can fold around a bend when a uniform axis move
 // jams. The transaction owns only the swept interiors. A replacement may
 // itself request another occupied stretch, including the buyer's old track.
 struct Patch {int n;vector<int> old,path;};
 vector<int> zDrop=vector<int>(V),zClaim=vector<int>(V),zBusy=vector<int>(N);
 vector<int> traceSeen=vector<int>(V),traceIndex=vector<int>(V);
 vector<Patch> patches;
 int zGen=0,zWork=0,traceGen=0,zDepth=0;
 long long zipCalls=0,zipWins=0,zipSteps=0;
 void place(Patch const &p,int tag){
   zBusy[p.n]=tag;
   for(size_t i=1;i+1<p.old.size();i++)zDrop[p.old[i]]=tag;
   for(size_t i=1;i+1<p.path.size();i++)zClaim[p.path[i]]=tag;
 }
 void appendPoint(vector<int>&path,int v){
   if(traceSeen[v]==traceGen){
     int pos=traceIndex[v];
     while((int)path.size()>pos+1){traceSeen[path.back()]=0;path.pop_back();}
   }else{traceSeen[v]=traceGen;traceIndex[v]=path.size();path.push_back(v);}
 }
 void stitch(vector<int>&p,int target,int dim){
   int s=dim==0?1:dim==1?W:WH;
   int t=coord(target,dim),from=coord(p.back(),dim);int step=t>from?s:-s,v=p.back();
   for(int i=0;i<abs(t-from);i++){v+=step;appendPoint(p,v);}
 }
 bool candidate(int n,int gainLeft,int parentDir,vector<int> const &hits,int depth);
 bool closeZipper(int gainLeft,int dir,int depth);
 bool zipper(int gain);

 // Buyers that need a common blocking wire may repay one displacement
 // together. Old copper is released before extrusion, so an obstructing
 // wire can also move directly into a buyer's vacated track.
 struct Bid {int n;Ptr oldTree,next;};
 vector<vector<Bid>> offers=vector<vector<Bid>>(N);
 vector<int> bidDepth=vector<int>(V),bidTag=vector<int>(V),bidParent=vector<int>(V);
 vector<int> reserved=vector<int>(V),netBid=vector<int>(N);
 int bidEpoch=0,market=0;
 long long groupPushTry=0,groupPushWin=0,groupBuyers=0,groupGain=0;
 bool pressureAuction=false;
 Bid makeBid();
 bool legalTogether(const vector<Bid>&b){
   ++market;
   for(auto &x:b){
     if(x.oldTree!=a.trees[x.n] || netBid[x.n]==market)return false;
     netBid[x.n]=market;
     for(auto [v,p]:x.next->edges){if(reserved[v]==market)return false;reserved[v]=market;}
   }
   return true;
 }
 void exchange(Bid bid);

 // The topology after contracting parallel edges is still a tree. Each
 // remaining edge can slide along the push axis. A bounded one-dimensional
 // port table chooses local shifts, including bends gradually returning to
 // their original track, while every unaffected port stays fixed.
 vector<int> wMoved=vector<int>(N),wClaim=vector<int>(V),wLo=vector<int>(V),wHi=vector<int>(V),wAt=vector<int>(V);
 vector<array<int,15>> wCosts=vector<array<int,15>>(V);
 vector<array<unsigned char,15>> wChoice=vector<array<unsigned char,15>>(V);
 vector<int> rowCost=vector<int>(max({W,H,L})+1);
 vector<Bid> waveBids;
 int waveGen=0,waveBudget=0,waveArea=0,wavePeak=0;
 long long waveCalls=0,waveFits=0,waveBoards=0,waveShifts=0;
 Ptr elastic(int n,int axisId,const vector<int>&hits,int price,int reach);
 void wavePlace(Bid const &b,bool on){
   wMoved[b.n]=on?waveGen:0;
   for(auto [v,p]:b.next->edges)wClaim[v]=on?waveGen:0;
 }
 // A blocker may move onto the copper just released by another bundle member.
 // Splice only between fixed ports on one unbranched stretch of the donor.
 vector<int> fullTrail,localSpan,spliceMarks=vector<int>(V),altMarks=vector<int>(V),altPar=vector<int>(V);
 vector<vector<Ptr>> recent=vector<vector<Ptr>>(N);
 int spliceGen=0,altGen=0;long long reused=0;
 // A long pushed segment may have to leave its track and its layer together.
 // Sweep fixed transverse slices of a bounded tube between two unchanged
 // ports. The forward coordinate never backtracks. Each slice uses four
 // linear distance transforms, without a queue or an unrestricted maze.
 vector<int> ribbonDist,ribbonPred,ribbonCell,ribbonFee,ribbonTag=vector<int>(V);
 int ribbonEpoch=0;
 template<bool COMPACT> bool tubeDP(int n,int l,int r,int price,vector<int>&path);
 bool tube(int n,int l,int r,int price,vector<int>&path);

 void corridorOptions(int n,const vector<int>&hits,vector<pair<int,Ptr>>&out,int credit);

 bool closeWave(int gain,int depth);
 long long springTries=0,springWins=0,springGain=0,springWork=0;
 int peakAcceptedWidth=0,peakAcceptedDepth=0;
 bool relaxHoles(int before,const vector<Ptr> &original);

 bool wave(Bid const &bid);

 int elasticRate=config.ELASTICRATE;
 vector<int> retained=vector<int>(V),treeDist=vector<int>(V),retainGenTag=vector<int>(V);
 int retainGen=0;
 Ptr fanTree(int n,int keepPct,int price);
 long long newPlans=0,newFits=0;
 void tryTree(){
   int n=choose();auto t=fanTree(n,30+w.rnd(70),w.rnd(3)?15+w.rnd(100):160+w.rnd(400));
   ++newPlans;if(!t || t->score>=a.trees[n]->score)return;
   Bid b{n,a.trees[n],t};if(wave(b))++newFits;else if(w.rnd(3)==0)exchange(b);
 }

 // Anchor the ends of a degree-two stretch to their existing tree. Each
 // ancestor is a possible entry shaft; each descendant is a possible exit.
 // Price only current occupancy while choosing the middle-plane crossing.
 int liftRate=config.LIFTRATE;
 LiftTotals liftStats;
 vector<int> liftSpan,liftMark=vector<int>(V),liftDist=vector<int>(V),liftPred=vector<int>(V),liftSource=vector<int>(V);
 int liftEpoch=0;
 bool liftProposal(int &gain);
 // A blocker that cannot translate rigidly gets a fixed-port dogleg. The
 // hypothetical footprint includes the whole bundle's released copper.
 vector<int> dogSpanTag=vector<int>(V),dogSeen=vector<int>(V),dogDist=vector<int>(V),dogParent=vector<int>(V);
 int dogEpoch=0,dogQuota=0;
 bool detourPatch(int n,vector<int> const &span,int credit,int toll,int pad,vector<int>&path);
 bool closeDog(int credit,int depth);
 bool dogleg(int gain);

 // A branch can enter the middle plane from any retained point of its own
 // tree. The old chain is removed back to its first fixed junction. A new
 // entry in that chain retains its prefix. Descendants never feed themselves.
 vector<int> branchTag=vector<int>(V),chainPos=vector<int>(V);
 bool graftLift(int &gain);

 void layerLift(bool opening=false);
 // Assign each planar edge in a window to one of two adjacent layers.
 // When two distinct column groups already use both sites, the two
 // occupants can exchange places only if all their ports flip together.
 int permRate=config.PERMRATE;
 vector<int> permTag=vector<int>(V),permId=vector<int>(V),permGroups=vector<int>(V);
 int permEpoch=0;
 long long permCalls=0,permWins=0,permGain=0;
 long long excited=0,excitedPorts=0;
 void planeSwap(int rx=-1,int ry=-1,int side=0,int field=0,int moveDim=2,int lead=-1);

 // Enumerate the layers of the through wires across a short line of XY
 // columns. At a column, every tree group keeps its entry and outgoing
 // ports connected by a vertical interval. The intervals of distinct
 // groups cannot overlap, but their order can change between columns.
 // Perpendicular exits and all endpoints outside the line remain fixed.
 int loomRate=config.LOOMRATE;
 long long loomTries=0,loomWins=0,loomGain=0;
 void layerStrip();
 int settingLimit=config.LOOMWORK;

 int forestRate=config.FORESTRATE;
 void attempt();
};

void pushPhase(Worker &w,double stop);

struct PushCounters {
    long long loomOpen=0,loomFits=0,loomAll=0,loomCalls=0;
    int liftOpenCount=0,liftOpenRaw=0,liftOpenAfter=0;
    LiftTotals openingLift,ongoingLift;
    long long swapOpen=0,swapWins=0,swapGain=0;
    PushStats globalPush;
};
extern PushCounters* pushCounters;

} // namespace routing
