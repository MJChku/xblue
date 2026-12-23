// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/core/types.hpp"
#include "routing/parallel/team.hpp"
#include "routing/refine/push.hpp"

namespace routing {

// A trial starts with a verified donor. Pick copper in its tree or in a
// narrow tube joining both parents' trees. Reserve the imported routes,
// then reconnect only the receiver nets touching those reservations.
struct CrossCounts {
  long long proposals=0,settled=0,settleGain=0,tries=0,placed=0,wins=0,gain=0,parents=0,border=0,shoveWins=0;
  void add(const CrossCounts &c){
    proposals+=c.proposals;settled+=c.settled;settleGain+=c.settleGain;tries+=c.tries;placed+=c.placed;wins+=c.wins;gain+=c.gain;
    parents+=c.parents;border+=c.border;shoveWins+=c.shoveWins;
  }
};

struct Transplant {
  Worker &w;
  Layout &a;
  vector<int> tube,fromDonor,seen,dist,queue;
  const Ptr *vacated=nullptr; bool exactRepair=false;
  vector<int> donorOwner=vector<int>(V,-1),claims=vector<int>(V);
  int claimEpoch=0; bool reservations=false;
  int epoch=0;
  CrossCounts counts;
  unique_ptr<DirectedPush> borderShove;
  Transplant(Worker &w):w(w),a(w.a),tube(V),fromDonor(V),seen(V),dist(V){}
  Ptr trace(int n,const Ptr &old,const Ptr &source,int radius,int price,bool requireImport);
  void indexDonor(const vector<Ptr>&donor){
    fill(donorOwner.begin(),donorOwner.end(),-1);
    for(int n=0;n<N;n++)for(auto [v,p]:donor[n]->edges)donorOwner[v]=n;
  }
  int resettle(int before,int n,const vector<int>&border);
  bool trade(const vector<Ptr>&donor);
  bool trial(const vector<Ptr>&donor);
  bool patchTrial(const vector<Ptr> &donor);
  bool fit(int n,const vector<int>&group,const vector<Ptr>&imports,const vector<Ptr>&donor);
};

void transplantPhase(Worker &w,vector<Team>&teams,int g,int k,double end);

struct TransplantData {
    CrossCounts allCross;
    vector<vector<Ptr>> parentsAtCut;
};
extern TransplantData* transplantData;

} // namespace routing
