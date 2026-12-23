// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/core/types.hpp"
#include "routing/refine/transplant.hpp"

namespace routing {

struct RouteDistance {int nets=0,cells=0;};

RouteDistance distanceFrom(const Layout& a,const Layout& b);

struct LinkStats {
  int trials=0,placements=0,failed=0,repairs=0,rawWins=0,mixWins=0,finishWins=0;
  int rawGain=0,mixGain=0,finishGain=0,farNets=0,farCells=0;
  int distantWin=0,distantGain=0,distantA=0,distantB=0,distantChild=0,distantN=0,distantM=0,distantCells=0;
  int bestA=0,bestB=0,bestChild=0,bestNets=0,bestCells=0;
  int minParents=100000,maxParents=0; long long parentSum=0,pcells=0;
  double linkTime=0,refineTime=0,publicationTime=0,waitTime=0;
};

vector<Ptr> readFamily(Team &family);

vector<Ptr> readChampion();

bool placeGroup(Transplant &x,const vector<Ptr>&donor,const vector<int>&group,int &repairs);

bool separatedMix(Transplant &x,const Layout &from,const Layout &to,int penalty,
                  int offset,int strength,int axis,int &repairCount,double until);

struct CrossoverWindow {
  int x0,x1,y0,y1;
  bool inside(int v)const{return px[v]>=x0 && px[v]<=x1 && py[v]>=y0 && py[v]<=y1;}
};

struct PortComponent {
  int net,head,entry;
  vector<int> ends;
};

struct PortRepair {
  Worker &w;const Layout &donor;
  vector<int> occupied,component,joined,parent,depth,terminalTag;
  vector<int> occupancyStamp=vector<int>(V);int proposal=0;
  bool changed=false;int epoch=0;
  PortRepair(Worker &worker,const Layout &other):w(worker),donor(other),occupied(V),component(V),joined(V),parent(V),depth(V),terminalTag(V){}
  // The fixed entry and each outgoing boundary edge preserve root distance
  // accounting for every downstream sink. Internal forks may move freely.
  bool repair(const CrossoverWindow &box,vector<int> netsToMove,double stop);
};

struct WindowStats{long long windows=0,targets=0,tried=0,same=0,changed=0;};

CrossoverWindow chooseWindow(Worker &w,const Layout &a,const Layout &b,bool regional,int id);

void pathChild(Worker &w,vector<Ptr> base,vector<Ptr> donor,bool regional,double end,int id,bool landing=false);

struct CrossoverCounters {
    LinkStats linkData[16][2];
    WindowStats windowStats[16];
};
extern CrossoverCounters* crossoverCounters;

} // namespace routing
