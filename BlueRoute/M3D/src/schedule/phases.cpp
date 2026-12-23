// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/refine/move.hpp"
#include "routing/refine/make_room.hpp"
#include "routing/config/config.hpp"
#include "routing/construct/planning.hpp"
#include "routing/core/geometry.hpp"
#include "routing/core/layout.hpp"
#include "routing/core/verify.hpp"
#include "routing/parallel/exchange.hpp"
#include "routing/parallel/incumbent.hpp"
#include "routing/parallel/leases.hpp"
#include "routing/parallel/team.hpp"
#include "routing/parallel/worker.hpp"
#include "routing/refine/anneal.hpp"
#include "routing/refine/crossover.hpp"
#include "routing/refine/descent.hpp"
#include "routing/refine/exchange_policy.hpp"
#include "routing/refine/layer_projection.hpp"
#include "routing/refine/push.hpp"
#include "routing/refine/transplant.hpp"
#include "routing/refine/weave.hpp"
#include "routing/schedule/clock.hpp"
#include "routing/schedule/excursion.hpp"
#include "routing/schedule/phases.hpp"
#include "routing/schedule/trace.hpp"

namespace routing {

template<class Share>
void excursionPhase(Worker &w,double begin,double stop,int cycle,Share share){
  vector<Ptr> startTrees;
  {startTrees=incumbent.trees;}
  w.forget();restoreTrees(w.a,startTrees);
  w.tutorFee=w.bias=0;w.building=false;
  int start=w.a.score,localBest=start;tset(14,start);
  ExcursionTrace r{cycle,omp_get_thread_num(),start,start,start,start,start,start,{}};
  const double hotEnd=begin+.01*clamp(config.HOTPCT,1,80)*(stop-begin);
  w.groupDeadline=hotEnd;
  const int savedThreshold=w.threshold;
  int attempts=0;
  while(seconds()<hotEnd){
    if(attempts++%gridLength(96)==0)w.evaluateShoves();
    int remaining=min(localBest,incumbent.score)+excursion-w.a.score;
    w.threshold=max(0,remaining);
    w.exchangeSlack=min(240,w.threshold);
    w.share=2+w.rnd(8);w.radius=4+w.rnd(12);w.shove=2+w.rnd(46);
    w.joint=w.rnd(6)!=0;w.recursive=w.rnd(2);w.secondOrder=w.rnd(2);
    w.wrong=w.rnd(97);w.rotation=w.rnd(6);w.noise=w.rng();w.jitter=2+w.rnd(42);
    int n=w.rnd(N),v=nets[n].sink[w.rnd(nets[n].sink.size())];
    const auto &edges=w.a.trees[n]->edges;
    int anchor=edges[w.rnd(edges.size())].first;
    w.kickCenter=w.rnd(3)?anchor:-1;w.kickRadius=gridLength(2+w.rnd(7));
    int roll=w.rnd(100),before=w.a.score,kind=0;
    const Move* move;
    if(roll<8 && cycleEnabled){kind=0;move=&moves::cycle;}
    else if(roll<25 && exchangeEnabled){kind=1;move=config.REPAIRWAVE?&moves::fastExchange:&moves::exchange;}
    else if(roll<52){kind=2;move=&moves::rebuild;}
    else if(roll<75){kind=3;move=&moves::relayer;}
    else{kind=4;move=&moves::branch;}
    auto trial = move->propose(w,{n,v,hotEnd});
    if(!trial)continue;
    int cap=min(localBest,incumbent.score)+excursion;
    if(w.a.score>cap && trial.delta()>=0){trial.reject();continue;}
    if(w.a.score!=before || any_of(w.modified.begin(),w.modified.end(),[&](int m){
       return w.original[m] && w.original[m]->edges!=w.a.trees[m]->edges;
    }))++r.kept[kind];
    trial.apply();r.peak=max(r.peak,w.a.score);localBest=min(localBest,w.a.score);
    if(w.a.score<incumbent.score)checkedRoute(w.a);
  }
  r.hotEnd=w.a.score;r.low=r.hotEnd;
  w.kickCenter=-1;w.exchangeSlack=0;w.threshold=-1;tset(15,w.a.score);
  // A private exact-descent call does not import another walker's trees.
  // Small slices publish compatible gains during the descent.
  share(hotEnd);
  int roomSlice=0;
  for(double at=hotEnd;at<stop;){
    double prev=at;
    at=min(stop,at+exchangeQuantum);
    if(config.MAKEROOM && omp_get_thread_num()%4==cycle%4 &&
       (config.MAKEROOM==1 || (roomSlice++%gridLength(4))==0))
      room::cycle(w,prev+(at-prev)*.16);
    refine(w,at,true);
    r.low=min(r.low,w.a.score);
    if(w.a.score<incumbent.score)checkedRoute(w.a);
    if(at<stop)share(at);
  }
  r.finish=w.a.score;r.globalEnd=incumbent.score;w.threshold=savedThreshold;
  #pragma omp critical(excursion_log)
  excursionData->excursionLog.push_back(r);
}

void selectStream(Worker &w,int id,unsigned shift,unsigned width,bool lastCycle){
  uint32_t stream=(masterSeed>>shift)&((1ULL<<width)-1);
  uint32_t prefix=uint32_t((masterSeed>>32)&((1ULL<<(shift-32+width))-1));
  // An upper field with bit ten set carries both a three-bit continuation
  // and a new last-cycle stream. Earlier search sees exactly the former.
  if(shift==53 && (stream&1024) && !lastCycle){
    stream&=7;prefix=(prefix&((1u<<21)-1))|(stream<<21);
  }
  if(!stream)return;
  seed_seq state{uint32_t(masterSeed),prefix,stream,uint32_t(shift+lastCycle),uint32_t(id)};
  w.rng.seed(state);
}

void integrate(Worker &w,vector<Team> &families,Team &elite,Exchange &exchange,
               int id,int threads,double construction,double processEnd,
               Exchange &branch,Exchange &otherBranch,bool twins,double joinAt){
  const int k=families.size();
  const int branchId=twins?id/2:id, branchSize=twins?threads/2:threads;
  const int joinedId=twins?branchId+(id%2)*branchSize:id;
  const int g=branchId%k;
  auto use=[&](Team &t,int index,int size){
    team=&t;activeLeases=&t.leases;role=index;teamSize=size;
  };
  auto useFamily=[&]{use(families[g],branchId/k,(branchSize-1-g)/k+1);};
  auto useElite=[&]{use(elite,id,threads);};
  double end=min(processEnd,59.);
  double opening=min(end,double(config.CHECK));
  double split=min(end,double(config.SPLIT));
  const double quantum=exchangeQuantum;
  bool selected=false;
  auto share=[&](double at,bool pool){
    if(twins && raceCut && !selected){
      branch.share(families,elite,branchId,branchSize,at,pool);
      if(at<raceCut)return;
      const Forest &own=branch.champion,&other=otherBranch.champion;
      bool useOther=own.empty() || (!other.empty() &&
        (treeTotal(other)<treeTotal(own) || (treeTotal(other)==treeTotal(own) && id%2)));
      const Forest &winner=useOther?other:own;
      if(!winner.empty()){
        incumbent.trees=winner;incumbent.score=treeTotal(winner);
        w.forget();loadSnapshot(w.a,winner);
        for(int n=0;n<N;n++){w.archive[n].clear();w.archive[n].push_back(winner[n]);}
        for(auto &f:families)Exchange::install(f,winner);
        Exchange::install(elite,winner);
      }
      selected=true;
      #pragma omp barrier
    }
    if(twins && !selected && at<joinAt)branch.share(families,elite,branchId,branchSize,at,pool);
    else exchange.share(families,elite,joinedId,threads,at,pool);
  };
  useFamily();selectStream(w,id,32,10);
  for(auto &group:families)if(!group.best)Exchange::install(group,incumbent.trees);
  w.forget();loadSnapshot(w.a,team->best->trees);
  for(double at=construction;at<opening;){
    at=min(opening,at+quantum);traceEnd=at;
    if(role==0 && k>1){tset(5,w.a.score);transplantPhase(w,families,g,k,at);}
    else if(role%2){tset(6,w.a.score);refine(w,at);}
    else {tset(7,w.a.score);pushPhase(w,at);}
    share(at,false);
    if(config.EARLYONLY && at<=11 && at+quantum>11)return;
  }
  share(opening,true);
  const int explorers=min(threads,config.EXPLORERS);
  int turn=0;
  for(double at=opening;at<split;++turn){
    at=min(split,at+quantum);traceEnd=at;
    useElite();
    if(id<explorers && k>1){
      tset(8,w.a.score);
      while(seconds()<at){
        int donor=(g+1+w.rnd(k-1))%k;
        pathChild(w,readChampion(),readFamily(families[donor]),(id+turn)%3!=0,at,id);
      }
    }else if(id<explorers+k && turn%2==0){
      useFamily();tset(9,w.a.score);refine(w,at);
    }else{
      if((turn+id)%7==0){tset(10,w.a.score);layerPhase(w,min(at,seconds()+.22),turn%3);}
      if((turn+id)%4==0){tset(7,w.a.score);pushPhase(w,at);}
      else if((turn+id)%4==1){tset(9,w.a.score);refine(w,at);}
      else {tset(11,w.a.score);annealPhase(w,at,turn%3==0);}
    }
    share(at,true);
  }
  useElite();
  auto schedule=[&](double stageStart,double stageEnd,int cycles,int polish,int landMS,int label){
    int walkers=clamp(config.WALKERS,1,threads);
    double finish=max(stageStart,stageEnd-clamp(polish,1,12));
    for(int cycle=0;cycle<cycles && finish>stageStart;cycle++){
      double lo=stageStart+(finish-stageStart)*cycle/cycles;
      double boundary=stageStart+(finish-stageStart)*(cycle+1)/cycles;
      double descentEnd=max(lo,boundary-.001*landMS);
      if(label==16 && cycle+1==cycles && (masterSeed>>63))selectStream(w,id,53,11,true);
      int epoch=label+cycle;tCycle=epoch+1;
      traceEnd=descentEnd;int anchor=incumbent.score;
      Forest own;
      auto assist=[&](double stop){
        if((id+cycle)%3==0){tset(12,w.a.score);annealPhase(w,stop,true);}
        else {tset(13,w.a.score);refine(w,stop);}
      };
      if(id<walkers){
        excursionPhase(w,lo,descentEnd,epoch,[&](double at){share(at,true);});
        if(checkedRoute(w.a))own=w.a.trees;
        tset(16,w.a.score);recombine(w,false);
      }else{
        double at=lo+.01*clamp(config.HOTPCT,1,80)*(descentEnd-lo);
        assist(at);share(at,true);
        while(at<descentEnd){
          at=min(descentEnd,at+exchangeQuantum);assist(at);
          if(at<descentEnd)share(at,true);
        }
      }
      exchangeData->landed[id].trees=own;
      share(descentEnd,true);traceEnd=boundary;
      if(id<walkers && !own.empty()){
        Forest other;int first=w.rnd(walkers);
        for(int n=0;n<walkers;n++){
          int j=(first+n)%walkers;
          if(j!=id && (!twins || descentEnd>=joinAt || j%2==id%2) && !exchangeData->landed[j].trees.empty()){other=exchangeData->landed[j].trees;break;}
        }
        if(!other.empty()){
          auto &m=exchangeData->measured[id];++m.crosses;
          Layout a,b;loadSnapshot(a,own);loadSnapshot(b,other);
          m.maxDistance=max(m.maxDistance,distanceFrom(a,b).nets);
          int parentBest=min(a.score,b.score);Forest child=own;
          tset(18,w.a.score);
          auto blend=[&](const Forest &donor){
            Forest mixed;if(weave(child,donor,mixed)>0){
              loadSnapshot(w.a,mixed);
              if(checkedRoute(w.a)){child=move(mixed);++m.children;tlog(3,w.a.score,0);}
            }
          };
          blend(other);int offset=w.rnd(walkers);
          for(int n=0;n<walkers && seconds()+.4<boundary;n++){
            int j=(offset+n)%walkers;
            if(j!=id && (!twins || descentEnd>=joinAt || j%2==id%2) && !exchangeData->landed[j].trees.empty())blend(exchangeData->landed[j].trees);
          }
          if(config.ANCHORMIX)blend(readChampion());
          offer(elite,child);
          int best=treeTotal(child);
          if(seconds()+.05<boundary){
            tset(19,w.a.score);pathChild(w,child,other,true,boundary,id,true);
            if(w.a.score<best && checkedRoute(w.a)){child=w.a.trees;best=w.a.score;}
          }
          restoreTrees(w.a,child);
          if(seconds()<boundary){
            tset(20,w.a.score);refine(w,boundary,true);
            if(w.a.score<best && checkedRoute(w.a)){best=w.a.score;offer(elite,w.a.trees);}
          }
          if(best<parentBest){++m.wins;m.gain+=parentBest-best;}
          if(best<anchor){++m.anchorWins;m.anchorGain+=anchor-best;}
        }
      }else assist(boundary);
      share(boundary,true);
    }
    w.forget();sync(w);tCycle=label+40;
    for(double at=finish;at<stageEnd;){
      at=min(stageEnd,at+quantum);traceEnd=at;
      if(id%8==0){tset(21,w.a.score);pushPhase(w,at);}
      else if(id%8==1){tset(22,w.a.score);cleanFinish(w,at);}
      else {tset(23,w.a.score);refine(w,at);}
      share(at,true);
    }
  };
  selectStream(w,id,42,11);
  schedule(split,end,clamp(config.CYCLES,1,12),config.FINALPOLISH,config.LANDMS,0);
  if(processEnd>end)selectStream(w,id,53,11);
  if(processEnd>end)
    schedule(end,processEnd,clamp(config.NEXTCYCLES,1,12),config.NEXTPOLISH,config.NEXTLAND,16);
  const int tailWork=clamp(config.TAILWORK,0,24);
  if(tailWork){
    // Branch only after the complete R29 process has regenerated its record
    // prefix. One more operation-counted excursion shares the same cap.
    schedule(processEnd,processEnd+tailWork,1,2,1200,32);
  }
}

} // namespace routing
