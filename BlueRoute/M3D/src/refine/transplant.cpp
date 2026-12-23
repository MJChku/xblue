// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/refine/move.hpp"
#include "routing/config/config.hpp"
#include "routing/core/geometry.hpp"
#include "routing/core/verify.hpp"
#include "routing/parallel/team.hpp"
#include "routing/parallel/worker.hpp"
#include "routing/refine/push.hpp"
#include "routing/refine/transplant.hpp"
#include "routing/refine/weave.hpp"
#include "routing/schedule/clock.hpp"

namespace routing {

Ptr Transplant::trace(int n,const Ptr &old,const Ptr &source,int radius,int price,bool requireImport){
    ++epoch;queue.clear();
    auto mark=[&](int v){if(tube[v]!=epoch){tube[v]=epoch;queue.push_back(v);}};
    for(auto [v,p]:old->edges)mark(v);
    for(auto [v,p]:source->edges){mark(v);fromDonor[v]=epoch;}
    if(vacated)for(auto [v,p]:(*vacated)->edges)if(a.owner[v]<0)mark(v);
    size_t first=0;
    for(int r=0;r<radius;r++){
      size_t last=queue.size();
      for(size_t j=first;j<last;j++)for(int u:adj[queue[j]])if(u>=0)mark(u);
      first=last;
    }
    auto &net=nets[n];int root=net.root,left=net.sink.size(),rotation=w.rnd(6);
    int bias=(vacated || exactRepair)?0:w.rnd(3),target=-1;
    auto h=[&](int v){return target<0?0:4*lower(v,target);};
    auto &q=w.q;q.reset();q.push(root,-1,0,h(root));
    while(left){
      int u=q.pop();if(u<0)return {};
      if(terminal[u]==n && !--left)break;
      for(int j=0;j<6;j++){
        int v=adj[u][(j+rotation)%6];
        if(v<0 || tube[v]!=epoch || q.closed[v]==q.epoch || (reservations && claims[v]==claimEpoch) || (pin[v]>=0 && pin[v]!=n))continue;
        int fee=0,m=a.owner[v];
        if(m>=0 && m!=n){
          if(price<0)continue;
          fee=price*(1+min(3,a.load[v]))+(!a.interior(v)?12:0);
        }
        q.push(v,u,q.d[u]+4*delay(u,v)+fee+(fromDonor[v]!=epoch)*bias,h(v));
      }
    }
    auto t=make_shared<Tree>();seen[root]=epoch;dist[root]=0;t->edges.emplace_back(root,-1);
    bool imported=false;
    for(int sink:net.sink){
      int first=t->edges.size();
      for(int u=sink;seen[u]!=epoch;u=q.par[u]){
        if(q.par[u]<0)return {};
        seen[u]=epoch;t->edges.emplace_back(u,q.par[u]);
        if(fromDonor[u]==epoch && a.owner[u]!=n)imported=true;
      }
      reverse(t->edges.begin()+first,t->edges.end());
      for(int i=first;i<(int)t->edges.size();i++){
        auto [v,p]=t->edges[i];dist[v]=dist[p]+delay(p,v);t->space+=spaceCost(v,p);
      }
      t->score+=dist[sink];
    }
    if(requireImport && !imported)return {};
    return t;
  }

int Transplant::resettle(int before,int n,const vector<int>&border){
    int start=a.score;
    if(start>before+64 || (start>=before && w.rnd(3)))return 0;
    if(!borderShove)borderShove=make_unique<DirectedPush>(w);
    else borderShove->refresh();
    ++borderShove->waveGen;
    vector<int> participants=w.modified;
    auto &vacancy=w.original[n];
    vector<pair<int,int>> contacts;
    for(auto [v,p]:vacancy->edges)if(a.owner[v]<0)for(int u:adj[v])if(u>=0 && a.owner[u]>=0)
      contacts.emplace_back(a.owner[u],u);
    for(int i=0;i<4 && !contacts.empty();i++){
      auto [m,u]=contacts[w.rnd(contacts.size())];
      if(find(participants.begin(),participants.end(),m)==participants.end())participants.push_back(m);
    }
    shuffle(participants.begin(),participants.end(),w.rng);
    int cap=min<int>(participants.size(),6);
    for(int j=0;j<cap;j++){
      int m=participants[j],dir=w.rnd(3);
      for(int step=0;step<2;step++){
        auto t=borderShove->elastic(m,(dir+step)%3,{},3000000,8);
        if(!t || t->score>=a.trees[m]->score)continue;
        w.save(m);a.remove(m);a.put(m,t);borderShove->refresh();
      }
    }
    // Spend a bounded burst on a transplanted group, including mildly
    // uphill legal placements. The proposal and all its border shoves use
    // one ancestor and a single final exact acceptance test.
    if(a.score<=before+48 && !w.rnd(4)){
      vector<Ptr> ancestor=a.trees;
      for(int m:w.modified)ancestor[m]=w.original[m];
      w.forget();
      borderShove->patchNets=&participants;
      double limit=seconds()+0.012;
      for(int j=0;j<128 && (j%8 || seconds()<limit);j++)borderShove->attempt();
      borderShove->patchNets=nullptr;
      w.forget();
      for(int m=0;m<N;m++)if(a.trees[m]!=ancestor[m]){
        w.modified.push_back(m);w.original[m]=ancestor[m];
      }
    }
    return start-a.score;
  }

bool Transplant::trade(const vector<Ptr>&donor){
    ++counts.proposals;
    int first=w.rnd(N),best=-1000000;
    for(int j=0;j<12;j++){
      int m=w.rnd(N),delta=a.trees[m]->score-donor[m]->score;
      if(a.trees[m]==donor[m])continue;
      int key=(delta+6)*(1+w.rnd(8));
      if(key>best){first=m;best=key;}
    }
    if(best<=0)return false;
    // Directed contacts in both directions: trees preventing the requested
    // import, and donor trees that stand to use the vacated receiver track.
    vector<int> group{first},votes(N);
    int cap=2+w.rnd(5);
    for(int i=0;i<cap-1;i++){
      int m=group[i];
      for(auto [v,p]:a.trees[m]->edges){int other=donorOwner[v];if(other>=0 && other!=m)votes[other]+=2;}
      for(auto [v,p]:donor[m]->edges){int other=a.owner[v];if(other>=0 && other!=m)votes[other]+=3;}
      int next=-1,score=0;
      for(int o=0;o<N;o++)if(votes[o] && find(group.begin(),group.end(),o)==group.end()){
        int key=(min(50,votes[o])+min(20,max(-10,(a.trees[o]->score-donor[o]->score)/4)))*(3+w.rnd(6));
        if(key>score){score=key;next=o;}
      }
      if(next<0)break;
      group.push_back(next);
    }
    if(group.size()<2)return false;
    ++counts.tries;int before=a.score;
    if(w.rnd(3)==0)shuffle(group.begin(),group.end(),w.rng);
    for(int m:group){w.save(m);a.remove(m);}
    ++claimEpoch;reservations=true;
    vector<Ptr> imports;bool inherited=false;
    for(int m:group){
      auto &old=w.original[m];auto &parent=donor[m];
      int price=w.rnd(5)?-1:16+w.rnd(80);
      auto t=trace(m,old,parent,1+w.rnd(4),price,false);
      if(!t){reservations=false;w.rollback();return false;}
      if(t->edges!=old->edges){
        ++epoch;for(auto [v,p]:old->edges)seen[v]=epoch;
        for(auto [v,p]:t->edges)if(donorOwner[v]==m && seen[v]!=epoch){inherited=true;break;}
      }
      for(auto [v,p]:t->edges)claims[v]=claimEpoch;
      imports.push_back(t);
    }
    reservations=false;
    if(!inherited){w.rollback();return false;}
    int guess=a.score;for(auto &t:imports)guess+=t->score;
    if(guess>=before+48){w.rollback();return false;}
    // Clear the entire group's border in one transaction. Pin locations
    // and each displaced tree's exterior ports stay fixed.
    vector<int> path,border;++w.lseq;
    for(auto &t:imports)for(auto [v,p]:t->edges){
      w.locked[v]=w.lseq;
      int m=a.owner[v];if(m<0)continue;path.push_back(v);
      if(find(border.begin(),border.end(),m)==border.end())border.push_back(m);
    }
    if(border.size()>8){w.rollback();return false;}
    if(!path.empty()){
      w.radius=4+w.rnd(9);w.secondOrder=w.rnd(4)==0;
      if(w.clearCorridor(first,path)>=0){w.rollback();return false;}
      for(int v:path)if(a.owner[v]>=0){w.rollback();return false;}
    }
    for(size_t i=0;i<group.size();i++)a.put(group[i],imports[i]);
    ++counts.placed;
    int bonus=resettle(before,first,border);
    MoveTrial trial(w,before,true);
    int gain=-trial.delta();
    if(gain<=0 || !checkedRoute(a) || !publish(w)){trial.reject();return false;}
    ++counts.wins;counts.gain+=gain;counts.parents+=group.size();counts.border+=border.size();counts.shoveWins+=!border.empty();counts.settled+=bonus>0;counts.settleGain+=bonus;
    trial.apply();return true;
  }

bool Transplant::trial(const vector<Ptr>&donor){
    int n=-1,best=-1000000;
    for(int j=0;j<16;j++){
      int m=w.rnd(N);if(a.trees[m]==donor[m])continue;
      int delta=a.trees[m]->score-donor[m]->score;
      int key=(delta+6)*(2+w.rnd(10));
      if(key>best){best=key;n=m;}
    }
    if(n<0)return false;
    ++counts.proposals;
    vector<int> group{n};
    vector<Ptr> imports;
    bool raw=w.rnd(100)<config.RAW;
    auto seed=raw?donor[n]:trace(n,a.trees[n],donor[n],w.rnd(3),w.rnd(5)?6+w.rnd(40):-1,true);
    if(!seed || seed==a.trees[n] || seed->score>=a.trees[n]->score+40)return false;
    bool newSites=false;for(auto [v,p]:seed->edges)if(a.owner[v]!=n){newSites=true;break;}
    if(!newSites)return false;
    imports.push_back(seed);
    // An obstructing tree may itself improve by taking the same parent's
    // route. All raw donor trees are pairwise compatible.
    if(raw){
      int cap=1+w.rnd(4);
      for(size_t i=0;i<group.size() && (int)group.size()<cap;i++){
        vector<int> hits(N);
        for(auto [v,p]:imports[i]->edges)if(a.owner[v]>=0)++hits[a.owner[v]];
        int next=-1,rank=0;
        for(int m=0;m<N;m++)if(hits[m] && find(group.begin(),group.end(),m)==group.end()){
          int value=3*hits[m]+a.trees[m]->score-donor[m]->score+w.rnd(10)-8;
          if(value>rank){rank=value;next=m;}
        }
        if(next>=0){group.push_back(next);imports.push_back(donor[next]);}
      }
    }
    return fit(n,group,imports,donor);
  }

bool Transplant::patchTrial(const vector<Ptr> &donor){
    int n=w.rnd(N);
    for(int j=0;j<5;j++){
      int m=w.rnd(N);
      if(a.trees[m]->score-donor[m]->score>a.trees[n]->score-donor[n]->score)n=m;
    }
    auto &edges=donor[n]->edges;int v=edges[w.rnd(edges.size())].first;
    Patch patch{px[v],py[v],2+w.rnd(10),1+w.rnd(16)};
    vector<Ptr> candidate;
    ++counts.proposals;
    if(weave(a.trees,donor,candidate,&patch)<=0)return false;
    vector<pair<int,int>> order;
    for(int m=0;m<N;m++)if(candidate[m]!=a.trees[m])
      order.emplace_back(candidate[m]->score-a.trees[m]->score,m);
    sort(order.begin(),order.end());++w.lseq;
    vector<int> group;vector<Ptr> imports;
    for(auto [delta,m]:order){
      if(group.size()>=8)break;
      bool occupied=false;
      for(auto [u,p]:candidate[m]->edges)if(w.locked[u]==w.lseq){occupied=true;break;}
      if(occupied)continue;
      group.push_back(m);imports.push_back(candidate[m]);
      for(auto [u,p]:candidate[m]->edges)w.locked[u]=w.lseq;
    }
    if(group.empty())return false;
    return fit(group[0],group,imports,donor);
  }

bool Transplant::fit(int n,const vector<int>&group,const vector<Ptr>&imports,const vector<Ptr>&donor){
    vector<int> border,path;
    ++counts.tries;
    int before=a.score;
    for(int m:group){w.save(m);a.remove(m);}
    ++w.lseq;
    for(auto &t:imports)for(auto [v,p]:t->edges){
      w.locked[v]=w.lseq;
      if(a.owner[v]<0)continue;
      path.push_back(v);int m=a.owner[v];
      if(find(border.begin(),border.end(),m)==border.end())border.push_back(m);
    }
    if(border.size()>12){w.rollback();return false;}
    bool shove=!border.empty() && w.rnd(100)<config.CLEARPCT;
    if(shove){
      w.radius=4+w.rnd(8);w.secondOrder=w.rnd(4)==0;
      if(w.clearCorridor(n,path)>=0){w.rollback();return false;}
      for(int v:path)if(a.owner[v]>=0){w.rollback();return false;}
    }else for(int m:border){w.save(m);a.remove(m);}
    for(size_t i=0;i<group.size();i++)a.put(group[i],imports[i]);
    if(!shove){
      shuffle(border.begin(),border.end(),w.rng);
      for(int m:border){
        auto t=trace(m,w.original[m],donor[m],1+w.rnd(4),-1,false);
        if(!t){w.rollback();return false;}
        a.put(m,t);
      }
    }
    ++counts.placed;
    int direct=before-a.score;
    // A lateral trunk transfer can lose slightly while releasing a cheap
    // middle-layer track. Resettle nets facing that track in the same trial.
    if(direct>=-config.SETDEBT && w.rnd(100)<config.SETTLE){
      vector<int> rank(N);
      auto released=w.original[n];
      for(auto [v,p]:released->edges)if(a.owner[v]<0){
        for(int u:adj[v])if(u>=0 && a.owner[u]>=0 && a.owner[u]!=n){
          int m=a.owner[u];rank[m]+=1+2*(ld[pz[u]]>ld[pz[v]]);
        }
      }
      vector<pair<int,int>> order;
      for(int m=0;m<N;m++)if(rank[m]){
        int regret=a.trees[m]->score;
        for(int t:nets[m].sink)regret-=lower(t,nets[m].root);
        if(regret>0)order.emplace_back(-min(32,rank[m])*(8+min(60,regret))*(1+w.rnd(6)),m);
      }
      int size=min<int>(order.size(),1+w.rnd(5));
      partial_sort(order.begin(),order.begin()+size,order.end());
      vacated=&released;
      for(int j=0;j<size;j++){
        int m=order[j].second;
        auto t=trace(m,a.trees[m],donor[m],1+w.rnd(3),-1,false);
        if(!t || t->score>=a.trees[m]->score)continue;
        w.save(m);a.remove(m);a.put(m,t);
      }
      vacated=nullptr;
    }
    resettle(before,n,border);
    MoveTrial trial(w,before,true);
    int gain=-trial.delta();
    if(gain<=0 || !checkedRoute(a) || !publish(w)){trial.reject();return false;}
    ++counts.wins;counts.gain+=gain;counts.settled+=gain>direct;counts.settleGain+=gain-direct;counts.parents+=group.size();
    counts.border+=border.size();counts.shoveWins+=shove;
    trial.apply();return true;
  }

void transplantPhase(Worker &w,vector<Team>&teams,int g,int k,double end){
  Transplant x(w);w.building=false;w.forget();
  int savedClear=w.clearanceRate,savedCut=w.cutClearRate;
  w.clearanceRate=w.cutClearRate=0;
  while(seconds()<end){
    int j=(g+1+w.rnd(k-1))%k;vector<Ptr> donor;
    {lock_guard guard(teams[j].lock);donor=teams[j].verified.trees;}
    if(!transplantData->parentsAtCut.empty() && !w.rnd(3))donor=transplantData->parentsAtCut[w.rnd(transplantData->parentsAtCut.size())];
    sync(w);x.indexDonor(donor);
    double next=min(end,seconds()+0.09);
    for(int i=0;i<512 && seconds()<next;i++){
      if(!w.rnd(5))x.patchTrial(donor);else if(w.rnd(5))x.trade(donor);else x.trial(donor);
    }
  }
  w.clearanceRate=savedClear;w.cutClearRate=savedCut;
  #pragma omp critical(cross_counts)
  transplantData->allCross.add(x.counts);
}

} // namespace routing
