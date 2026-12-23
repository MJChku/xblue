// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/refine/move.hpp"
#include "routing/config/config.hpp"
#include "routing/core/geometry.hpp"
#include "routing/parallel/team.hpp"
#include "routing/parallel/worker.hpp"
#include "routing/refine/descent.hpp"
#include "routing/refine/exchange_policy.hpp"
#include "routing/refine/weave.hpp"
#include "routing/schedule/clock.hpp"

namespace routing {

namespace {
const Move& chooseMove(Worker& w, int vertex, bool inStrip, bool inWindow) {
    if (exchangeEnabled && w.rnd(100) < exchangeRate) return config.REPAIRWAVE?moves::fastExchange:moves::exchange;
    if (w.rnd(100) < config.GROUP) return moves::group;
    if (w.rnd(100) < config.SLIDE) return moves::slide;
    if (w.rnd(100) < config.TIGHT) return moves::tight;
    if (w.rnd(100) < config.CUT) return moves::cut;
    if (w.rnd(100) < config.TRANSFER) return moves::transfer;
    if (w.rnd(100) < config.CHANNEL) return moves::channel;
    if (w.rnd(100) < config.BOX) return moves::box;
    if (w.rnd(100) < config.RELAYER) return moves::relayer;
    if (w.rnd(100) < config.PAIRS) return moves::pair;
    if (w.rnd(100) < config.BUNDLE) return moves::bundle;
    if (w.rnd(100) < config.VACANCY) return moves::vacancy;
    if (inStrip) return moves::strip;
    if (inWindow) return moves::repack;
    return vertex < 0 ? moves::rebuild : moves::branch;
}
}

std::atomic<long long> mvStat[24][4];
static const Move* mvList[]={&moves::cycle,&moves::exchange,&moves::fastExchange,&moves::group,&moves::slide,&moves::tight,&moves::cut,&moves::transfer,&moves::channel,&moves::box,&moves::relayer,&moves::pair,&moves::bundle,&moves::vacancy,&moves::strip,&moves::repack,&moves::rebuild,&moves::branch};
static const char* mvName[]={"cycle","exchange","fastExchange","group","slide","tight","cut","transfer","channel","box","relayer","pair","bundle","vacancy","strip","repack","rebuild","branch"};
int mvIndex(const Move&m){for(int i=0;i<18;i++)if(mvList[i]->stage==m.stage)return i;return 18;}
void mvRecord(int phase,const Move&m,int kind,long long val){(void)phase;mvStat[mvIndex(m)][kind]+=val;}
void mvReport(){if(!getenv("MOVESTATS"))return;fprintf(stderr,"MOVESTATS name tried staged accepted gain\n");for(int i=0;i<18;i++)fprintf(stderr,"MOVE %-12s %lld %lld %lld %lld\n",mvName[i],mvStat[i][0].load(),mvStat[i][1].load(),mvStat[i][2].load(),mvStat[i][3].load());}
void refine(Worker &w,double limit,bool privateStart){
  w.groupDeadline=limit;
  w.building=false;
  if(!privateStart && omp_get_thread_num()<config.WITNESSES){
    double window=min(limit,seconds()+config.PROOFSEC);
    while(seconds()<window){
      sync(w);w.makeWitnesses();vector<int> order(N);iota(order.begin(),order.end(),0);shuffle(order.begin(),order.end(),w.rng);
      for(int n:order){
        if(seconds()>=window)break;
        if(w.useWitnesses(n)){
          if(publish(w))w.forget();else {w.rollback();break;}
        }
      }
    }
  }
  vector<pair<int,int>> candidates;
  int loops=0, window=config.WINDOW,stripRate=config.STRIP;
  int islands=config.ISLANDS, epoch=gridLength(config.EPOCH);
  bool walk=role<(teamSize*islands+7)/16;
  int compact=config.COMPACT;
  bool local=walk && !privateStart && role<(teamSize*config.LOCAL+7)/16;
  int center=-1,box=0;
  if(!privateStart)sync(w);
  int walkMoves=0,mixed=0;
  while(seconds()<limit){
    if(!privateStart && !walk)sync(w);
    if(!privateStart && walk && loops && loops%4==0)sync(w);
    w.evaluateShoves();++loops;
    w.bias=!privateStart && walk && w.rnd(14)<compact?1+w.rnd(6):0;
    if(local){
      int net=w.rnd(N);
      for(int k=0;k<4;k++){
        int alt=w.rnd(N);
        auto regret=[&](int n){int g=w.a.trees[n]->score;for(int t:nets[n].sink)g-=lower(t,nets[n].root);return g;};
        if(regret(alt)>regret(net))net=alt;
      }
      auto &edges=w.a.trees[net]->edges;center=edges[w.rnd(edges.size())].first;box=gridLength(5+w.rnd(12));
    }
    candidates.clear();
    for(int n=0;n<N;++n){
      auto &e=w.a.trees[n]->edges;
      int hits=0;
      for(auto [v,p]:e){
        if(p<0)continue;
        if(local){
          if(abs(px[v]-px[center])>box || abs(py[v]-py[center])>box)continue;
          hits++;
        }else if(w.a.depth[v]<=lower(v,nets[n].root))continue;
        if(pin[v]<0 && w.a.child[v]==1 && w.rnd(local?8:45))continue;
        candidates.emplace_back(n,v);
      }
      if(local && hits){
        candidates.emplace_back(n,-1);
        int t=nets[n].sink[w.rnd(nets[n].sink.size())];
        candidates.emplace_back(n,t);
      }else if(!local)for(int j=0;j<3;j++)candidates.emplace_back(n,-1);
    }
    if(candidates.empty())return;
    shuffle(candidates.begin(),candidates.end(),w.rng);
    int count=local?gridLength(150+w.rnd(250)):candidates.size();
    for(int i=0;i<count && seconds()<limit;i++){
      if(!privateStart && !walk && i && i%12==0)sync(w);
      if(!privateStart && walk && ++walkMoves%epoch==0)mixed+=recombine(w,true);
      if(i && i%96==0)w.evaluateShoves();
      auto [n,v]=candidates[local?w.rnd(candidates.size()):i];
      if(v>=0 && (w.a.owner[v]!=n || (!local && w.a.depth[v]<=lower(v,nets[n].root))))continue;
      w.wrong=w.rnd(3)==0?w.rnd(16):0;w.share=8;
      w.radius=3+w.rnd(10);w.shove=4+w.rnd(68);
      w.recursive=w.rnd(2);bool cross=w.rnd(9)!=0;
      w.threshold=privateStart?-1:walk?(w.rnd(100)<12?w.rnd(9):0):-1;
      bool kick=local && i<gridLength(24);
      w.kickCenter=-1;
      if(kick){
        w.threshold=15+w.rnd(64);
        if(w.rnd(2)){w.kickCenter=(2+w.rnd(2))*WH+center%WH;w.kickRadius=gridLength(2+w.rnd(5));}
      }
      w.joint=w.rnd(100)<config.JOINT;
      w.secondOrder=w.rnd(100)<config.CASCADE;
      w.jitter=w.rnd(100)<config.JITTER?1+w.rnd(5):0;
      w.rotation=w.rnd(6);w.noise=w.rng();
      ++w.attempts;
      if(v<0)w.share=3+w.rnd(6);
      bool inWindow=v>=0 && w.rnd(100)<window;
      bool inStrip=w.rnd(100)<stripRate;
      if(inStrip)inWindow=false;
      if(inWindow)++w.windowAttempts;
      if(inStrip)++w.stripCount;
      int axis=w.rnd(2),across=w.rnd(3)?2:1-axis;
      MoveTarget target{n,v,limit,cross,axis,across,walk,cross?8:1};
      const Move &mv=chooseMove(w,v,inStrip,inWindow); mvRecord(0,mv,0,1);
      auto trial = mv.propose(w,target);
      if(trial){ mvRecord(0,mv,1,1);
        if(!walk && trial.delta()>=0){trial.reject();continue;}
        if(inWindow)++w.windowWins;
        if(inStrip)++w.stripWins;
        if(privateStart || walk || publish(w)){
          if(!privateStart && walk && trial.delta()<0)publish(w);
          ++w.accepted;mvRecord(0,mv,2,1);mvRecord(0,mv,3,-trial.delta());trial.apply();
        }
        else {trial.reject();sync(w);}
      }
    }
  }
  w.kickCenter=-1;
  if(privateStart){recombine(w,false);return;}
  if(walk)mixed+=recombine(w,false);
  if(config.DETAIL)fprintf(stderr,"clearbox %d/%d\n",w.clearanceHits,w.clearanceCalls);
  if(config.DETAIL)fprintf(stderr,"box %d/%d joint %d gain %d\n",w.boxWins,w.boxCalls,w.boxJoint,w.boxGain);
  if(config.DETAIL)fprintf(stderr,"channel %d/%d gain %d\n",w.channelWins,w.channelCalls,w.channelGain);
  if(config.DETAIL)fprintf(stderr,"donor %d/%d gain %d\n",w.donorWins,w.donorCalls,w.donorGain);
  if(config.DETAIL)fprintf(stderr,"cut %d/%d gain %d\n",w.cutWins,w.cutCalls,w.cutGain);
  if(config.DETAIL)fprintf(stderr,"soft %d/%d in %d\n",w.softBoxes,w.softTries,w.softCalls);
  if(config.DETAIL)fprintf(stderr,"layers %d/%d pairs %d/%d nodes %d bundles %d/%d vacancies %d/%d mixed %d clear %d/%d strip %d/%d window wins %d/%d accepted %d/%d\n",w.layerWins,w.layerTries,w.pairWins,w.pairCalls,w.searchNodes,w.bundledWins,w.bundledTries,w.vacancyWins,w.vacancyTries,mixed,w.jointClears,w.jointRuns,w.stripWins,w.stripCount,w.windowWins,w.windowAttempts,w.accepted,w.attempts);
}

void cleanFinish(Worker &w,double limit){
  w.forget();sync(w);
  w.building=false;w.kickCenter=-1;w.threshold=-1;w.bias=0;w.groupDeadline=limit;w.share=8;
  w.jitter=0;w.noise=w.rng();w.wrong=0;w.shove=20;w.radius=7;w.recursive=0;w.secondOrder=false;
  w.rotation=w.rnd(6);w.joint=true;
  auto visit=[&](bool success,int before){
    if(!success)return;
    if(w.a.score<before && publish(w))w.forget();else w.rollback();
  };
  int cycle=0;
  while(seconds()<limit){
    if(!(cycle++%5))sync(w);
    int n=w.rnd(N),best=-1;
    for(int j=0;j<4;j++){
      int m=w.rnd(N);
      int regret=w.a.trees[m]->score;for(int t:nets[m].sink)regret-=lower(t,nets[m].root);
      int score=(2+w.rnd(7))*regret/(1+int(nets[m].sink.size())/3);
      if(score>best){best=score;n=m;}
    }
    int before=w.a.score;bool ok;
    if(w.rnd(100)<54)ok=w.groupSearch(n,limit);
    else{
      auto &tree=w.a.trees[n];int v=tree->edges[w.rnd(tree->edges.size())].first;
      int side=6+w.rnd(9);ok=w.solveBox(w.pickAnchor(n,v,side),side,6+w.rnd(8));
    }
    visit(ok,before);
  }
}

} // namespace routing
