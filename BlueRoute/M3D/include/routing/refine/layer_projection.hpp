// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/core/types.hpp"
#include "routing/parallel/worker.hpp"

namespace routing {

// Contract each connected via column of a tree to one node. Each non-root
// node indexes the planar unit edge entering it. Repeated visits to an XY
// column remain distinct nodes, even when they belong to the same net.
struct FixedProjection {
 struct Node {
   int xy,net,par,weight,rootLayer,pins=0;
   vector<int> children;
 };
 Worker &w;
 vector<Node> g;
 vector<int> z,original,mask,nodeCost,mark,edgeMark,trialMask,firstEdge;
 vector<vector<int>> columns;
 vector<int> touched,changed,oldZ,ports;
 int stamp=0,score=0;
 long long tries=0,accepts=0,up=0,coupled=0,cutTries=0,cutFit=0,cutWin=0;

 FixedProjection(Worker &worker):w(worker),columns(WH){
   vector<int> at(V,-1);
   for(int n=0;n<N;n++)for(auto [v,p]:w.a.trees[n]->edges){
     int h;
     if(p>=0 && v%WH==p%WH)h=at[p];
     else{
       h=g.size();int par=p<0?-1:at[p];
       g.push_back({v%WH,n,par,w.a.load[v],pz[v],0,{}});
       columns[v%WH].push_back(h);z.push_back(pz[v]);
       if(par>=0){g[par].children.push_back(h);ports.push_back(h);}
     }
     at[v]=h;if(terminal[v]==n)g[h].pins|=1<<pz[v];
   }
   original=z;size_t m=g.size();mask.resize(m);nodeCost.resize(m);mark.resize(m);edgeMark.resize(m);trialMask.resize(m);
   for(int i=0;i<(int)m;i++){auto s=eval(i);mask[i]=s.first;nodeCost[i]=s.second;score+=s.second;}
 }
 pair<int,int> eval(int i)const;
 void begin(){++stamp;touched.clear();changed.clear();oldZ.clear();}
 void touch(int i){if(mark[i]!=stamp){mark[i]=stamp;touched.push_back(i);}}
 void change(int e,int dest){
   if(z[e]==dest)return;
   if(edgeMark[e]!=stamp){edgeMark[e]=stamp;changed.push_back(e);oldZ.push_back(z[e]);}
   z[e]=dest;touch(e);touch(g[e].par);
 }
 int prev(int e)const{
   int p=g[e].par;return p>=0 && g[p].par>=0 && !g[p].pins && g[p].children.size()==1?p:-1;
 }
 int next(int e)const{return !g[e].pins && g[e].children.size()==1?g[e].children[0]:-1;}
 void moveRun(int e,int dest,int left,int right){
   int old=z[e];
   for(int j=prev(e);left-->0 && j>=0 && z[j]==old;j=prev(j))change(j,dest);
   for(int j=next(e);right-->0 && j>=0 && z[j]==old;j=next(j))change(j,dest);
   change(e,dest);
 }
 void undo(){for(size_t k=0;k<changed.size();k++)z[changed[k]]=oldZ[k];}
 bool finish(double heat);
 void fast(double heat);

 // For a fixed bottom-to-top ordering, vertex disjointness is a strict
 // inequality between every endpoint height of consecutive column nodes.
 // Binary threshold variables encode all heights. Finite cut capacities
 // are exactly the sink-weighted planar and via costs.
 vector<int> id,lo,hi,lowNode,highNode,colMark,edgeTag;
 int window=0;
 int field=0,fx=0,fy=0,fr=0,pattern=0,extraVia=0;
 int proposalCost(int e,int layer)const;
 void excite(double heat){
   int e=ports[w.rnd(ports.size())],v=g[e].xy;
   fx=px[v];fy=py[v];fr=7+w.rnd(24);pattern=w.rnd(4);
   field=9+w.rnd(config.LAYERTILT);extraVia=w.rnd(12);
   orderCut(true,heat);field=extraVia=0;
 }
 void orderCut(bool whole,double heat);
 // Pick the desired heights of one tree in the full projection, then solve
 // the exact conditional layer DP for each obstructing tree. Scratch maps
 // are private. Only a disjoint joint assignment may leave this transaction.
 vector<int> startNet,orderNet,held,activeMask;
 vector<array<int,8>> dp;
 vector<array<unsigned char,8>> take;
 int draft=0;
 bool fitTree(int n,int penalty);
 void treeGroup(double heat);
 long long groupCalls=0,groupFit=0,groupGain=0;

 struct LayerTree {vector<unsigned char> height,bits;int value=0;};
 struct Ban {int i,level;};
 struct SearchState {vector<shared_ptr<LayerTree>> paths;vector<Ban> bans;int value=0;};
 vector<int> wallBits,banBits,idxNet,slotOwner,slotTime;int slotEpoch=0;
 long long searchCalls=0,searchRoots=0,searchNodes=0,searchImproved=0,searchSaved=0;
 int searchLimit=config.LAYERBRANCH;
 shared_ptr<LayerTree> conditional(int n,const vector<Ban>&bans);
 void jointSearch(double heat);

 void makeBids();
 bool install();
};

struct LayerReport {long long tries=0,accepted=0,up=0,joint=0,cuts=0,fit=0,wins=0;int failure=0;long long cbs=0,roots=0,nodes=0,improved=0,gain=0,groups=0,groupFit=0,groupGain=0;};

using LayerMetrics=array<int,4>;

LayerMetrics profile(const vector<Ptr>&trees);

void layerPhase(Worker &w,double stop,int cycle);

struct LayerCounters {
    long long openingA=0,openingB=0;
    LayerReport layerStats;
    vector<LayerMetrics> profileBefore,profileAfter;
    vector<int> beforeA,afterA;
    vector<double> spentA;
};
extern LayerCounters* layerCounters;

} // namespace routing
