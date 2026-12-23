// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include <functional>
#include "routing/refine/vacancy_walk.hpp"
#include "routing/parallel/session.hpp"
#include "routing/refine/weave.hpp"
#include "routing/construct/preparation.hpp"
#include "routing/construct/constructor.hpp"
#include "routing/config/config.hpp"
#include "routing/construct/planning.hpp"
#include "routing/construct/scaffold.hpp"
#include "routing/construct/skeleton.hpp"
#include "routing/core/geometry.hpp"
#include "routing/core/io.hpp"
#include "routing/core/layout.hpp"
#include "routing/core/verify.hpp"
#include "routing/parallel/exchange.hpp"
#include "routing/parallel/incumbent.hpp"
#include "routing/parallel/route.hpp"
#include "routing/parallel/team.hpp"
#include "routing/parallel/worker.hpp"
#include "routing/refine/compaction.hpp"
#include "routing/refine/crossover.hpp"
#include "routing/refine/exchange_policy.hpp"
#include "routing/refine/layer_projection.hpp"
#include "routing/refine/push.hpp"
#include "routing/refine/regional.hpp"
#include "routing/refine/make_room.hpp"
#include "routing/refine/chain_finish.hpp"
#include "routing/schedule/clock.hpp"
#include "routing/schedule/excursion.hpp"
#include "routing/schedule/phases.hpp"
#include "routing/schedule/trace.hpp"
#include "routing/search/cut.hpp"

namespace routing {

static int run(const Case& input, const std::function<bool(Solution)>& emit){
  RoutingSession session(input);
  prepareCase();
  double start=runStart=0;traceData->tStart=start;traceData->tOn=config.TRACE.has_value();
  if(traceData->tOn)for(auto&b:traceData->tbuf)b.reserve(1<<17);
  int threads=max(1,min(16,config.THREADS));uint32_t seed=uint32_t(masterSeed);
  if(config.MAKEROOM || config.ROOMFINISH)room::reset();
  if(config.ROOMINPUT){
    if(!config.MAKEROOM && !config.ROOMFINISH)return 2;
    resetVerification();incumbent={};
    Layout board=room::readBoard(*config.ROOMINPUT);
    if(!checkedRoute(board))return 2;
    room::finish(board,threads);
    if(!checkedRoute(board) || !emit({board.trees,board.score}))return 2;
    room::report();return 0;
  }
  if(config.VACANCYWALK && config.POLISHINPUT){
    incumbent={};resetVerification();
    Layout board=room::readBoard(*config.POLISHINPUT);
    if(!checkedRoute(board))return 2;
    vacancyWalk(board,threads);
    if(!checkedRoute(board))return 2;
    return emit({board.trees,board.score})?0:1;
  }
  mutex buildLock;
  const int requestedFamilies=clamp(config.K,1,threads);
  const double joinAt=clamp(config.JOINSEC,0,int(scheduleParts));
  const bool twins=joinAt>0 && requestedFamilies>=2 && threads%(2*requestedFamilies)==0;
  const int k=twins?requestedFamilies/2:requestedFamilies;
  const int directWorkers=clamp(config.DIRECTBUILD,0,threads);
  Exchange exchange(k),branches[]={Exchange(k),Exchange(k)};
  array<shared_ptr<const Scaffold>,2> pilots;
  array<double,2> pilotEnds{};
  const bool mixed=twins && pilotRule==2 && directWorkers>=2;
  array<int,16> firstScores{};
  array<vector<vector<Ptr>>,16> privateCandidates;
  array<vector<shared_ptr<const Scaffold>>,16> privatePlans;
  array<double,16> buildClock{};

  array<double,16> firstParent{};
  measurePilotPressure();prepareGeometry();options.resize(N);initMicro();
  Layout polishBoard; bool polish=config.POLISHINPUT.has_value(); if(polish){resetVerification(); polishBoard=room::readBoard(*config.POLISHINPUT); fprintf(stderr,"POLISHINPUT score=%d\n",polishBoard.score);}
  double end=start+scheduleParts;
  omp_set_dynamic(0);
  int failure=0;
  #pragma omp parallel num_threads(threads)
  {
    if(omp_get_num_threads()!=threads){
      #pragma omp single
      { fprintf(stderr,"ERROR incomplete OpenMP team\n"); failure=3; }
    } else {
    workClock={}; incumbent={}; resetVerification(); resetWeave();
    team=nullptr; activeLeases=nullptr; role=0; teamSize=16;
    tStage=0; tCycle=0; traceEnd=0; lastTime=0;
    int id=omp_get_thread_num();vector<Team> family(k);Team elite;
    const bool direct=id<directWorkers;
    const int group=twins?id/2%k:id%k;
    const unsigned groupSeed=directWorkers?(id%4==0?233221u:seed+(id%4)*2654435761u):seed;
    Worker w(groupSeed*17737u+unsigned(id)*8713u);
    w.archive.resize(N);
    double seedEnd=start+min<double>((end-start)*.26,config.STARTSEC.initial);
    { SkeletonBuilder builder(groupSeed*17737u+unsigned(id)*8713u,w);
    const Constructor& constructor = direct ? directConstructor() : rankedConstructor();
    double planEnd=start+config.PLANSEC;traceEnd=planEnd;
    tset(1,0);
    // Construct the shared direct pilot once from this input. Each direct worker
    // starts its independent completion at the same measured virtual boundary.
    int pilotIndex=mixed?id%2:0;
    auto &commonPilot=pilots[pilotIndex];
    auto &pilotEnd=pilotEnds[pilotIndex];
    if(direct && (id==0 || (mixed && id==1))){
      builder.relieved=pilotRule==1 || (mixed && pilotIndex==1);
      const int pilotWorker=4, pilotPass=2;
      builder.rng.seed(unsigned(config.PILOTSEED)*17737u+unsigned(pilotWorker)*8713u);
      builder.rng.discard(2328);
      Scaffold proposal;builder.capture=&proposal;builder.a=Layout();builder.building=true;
      builder.family=(pilotWorker+pilotPass)%16<config.SPATIAL;
      builder.forcePilot=true;
      bool ok=builder.construct(pilotWorker+pilotPass*threads,end);
      builder.forcePilot=false;builder.relieved=false;builder.capture=nullptr;pilotEnd=seconds();
      if(ok && !proposal.partial.empty())commonPilot=make_shared<Scaffold>(move(proposal));
    }
    for(int r=0;!direct && r<5 && seconds()<planEnd;r++){
      Scaffold proposal;builder.capture=&proposal;builder.a=Layout();builder.building=true;
      builder.family=(id+r)%16<config.SPATIAL;
      bool ok=builder.construct(id+r*threads,planEnd+1);
      builder.capture=nullptr;
      if(ok && !proposal.partial.empty()){
        privatePlans[id].push_back(make_shared<Scaffold>(move(proposal)));
      }
    }
    vector<shared_ptr<const Scaffold>> scaffolds;
    #pragma omp barrier
    for(int r=0;r<5;r++)for(int j=0;j<threads;j++)
      if((!mixed || id%2==j%2) && r<int(privatePlans[j].size()))scaffolds.push_back(privatePlans[j][r]);
    if(commonPilot)scaffolds.push_back(commonPilot);
    double completionStart=direct && commonPilot?pilotEnd:planEnd;
    setVirtual(completionStart);traceEnd=completionStart+config.STARTSEC.handoff;
    if(direct){
      builder.rng.seed(seed*17737u+unsigned(id)*8713u);
      w.rng.seed(seed*35731u+unsigned(id)*4217u);
    }
    stable_sort(scaffolds.begin(),scaffolds.end(),[](const auto &a,const auto &b){return a->forecast<b->forecast;});
    seedEnd=completionStart+config.STARTSEC.completion;
    builder.a=Layout();builder.building=true;
    if(polish){w.a=polishBoard;offer(family[group],w.a.trees);firstScores[id]=w.a.score;buildClock[id]=seconds();privateCandidates[id].push_back(w.a.trees);}
    for(int t=0;!polish && t<48 && seconds()<end;t++){
      if(t && seconds()>seedEnd){
        if(!privateCandidates[id].empty())break;
      }
      if(t){builder.a=Layout();builder.building=true;}
      int mode=id+t*threads;
      CompletionRequest request{id,t,mode,end,scaffolds,commonPilot.get()};
      if(constructor.complete(builder,w,request)){
        mode=request.mode;
        w.a=move(builder.a);tlog(7,w.a.score,0,t);
        if(builder.stagedFinish){
          w.building=true;w.joint=0;w.threshold=-1;w.bias=0;tset(3,w.a.score);
          if(!w.finishSkeleton(mode,end))continue;
        }
        tset(3,w.a.score);if(config.POLISH)w.polish(min(end,seedEnd+.65));
        array<int,3> checked;
        if(!verified(w.a,checked)){fprintf(stderr,"invalid candidate %d\n",w.a.score);continue;}
        if(config.LIFTMS.enabled>0){
          auto fallback=w.a.trees;int preLift=w.a.score;tset(4,w.a.score);
          w.forget();double openStart=seconds(),stop=min(end,openStart+.001*config.LIFTMS.duration);
          int changeA=0,changeB=0;
          if(corridorEnabled && config.COMPACTOPEN>0 && id%4<config.OPENWORK){
            compactWindow(w,min(stop,openStart+.001*config.COMPACTOPEN),false);
          }
          for(int pass=0;pass<2;pass++){
            int prev=w.a.score;
            double bound=pass==0?min(stop,openStart+.001*config.OPENMS):stop;
            FixedProjection p(w);
            if(L<=8 && !p.ports.empty() && p.score==prev){
              p.orderCut(true,0);
              while(seconds()<bound){p.jointSearch(0);p.treeGroup(0);p.orderCut(false,0);}
              p.install();
            }
            changeA+=prev-w.a.score;
            if(pass==0){
              prev=w.a.score;double planeEnd=max(bound,stop-.045);DirectedPush lift(w);
              while(seconds()<planeEnd){if(!w.rnd(4))lift.layerStrip();else if(w.rnd(4))lift.layerLift(true);else lift.planeSwap();}
              changeB+=prev-w.a.score;
            }
          }
          if(!checkedRoute(w.a))loadSnapshot(w.a,fallback);
          lock_guard guard(buildLock);++pushCounters->liftOpenCount;pushCounters->liftOpenRaw+=preLift;pushCounters->liftOpenAfter+=w.a.score;layerCounters->openingA+=changeA;layerCounters->openingB+=changeB;
        }
        tlog(8,w.a.score,0,group);offer(family[group],w.a.trees);
        if(!firstScores[id])firstScores[id]=w.a.score;
        if(privateCandidates[id].empty())buildClock[id]=seconds();
        privateCandidates[id].push_back(w.a.trees);
      }
    }
    }
    {
      #pragma omp barrier
      for(int j=0;j<threads;j++)if(!twins || id%2==j%2)for(auto &trees:privateCandidates[j])for(int n=0;n<N;n++){
        auto &v=w.archive[n];
        if(v.size()<32 && none_of(v.begin(),v.end(),[&](auto &t){return t->score==trees[n]->score && t->space==trees[n]->space;}))
          v.push_back(trees[n]);
      }
    }
    exchangeData->constructionEnd[id]=seconds()-start;
    double construction=min(end,double(config.PLANSEC+config.STARTSEC.handoff));
    if(twins){
      branches[id%2].share(family,elite,id/2,threads/2,construction,false);
      // A branch can fail to produce a legal parent on a difficult input.
      if(incumbent.trees.empty() && !branches[1-id%2].champion.empty()){
        incumbent.trees=branches[1-id%2].champion;incumbent.score=treeTotal(incumbent.trees);
      }
      #pragma omp barrier
    }else exchange.share(family,elite,id,threads,construction,false);
    if(incumbent.trees.empty()){
      #pragma omp atomic write
      failure=2;
    }
    #pragma omp barrier
    if(!failure)
    integrate(w,family,elite,exchange,id,threads,construction,end,branches[id%2],branches[1-id%2],twins,joinAt);
    setMeter(0);
    }
  }
  if(failure){ if(failure==2)fprintf(stderr,"ERROR no complete parent\n"); return failure; }
  incumbent.history=exchange.history;incumbent.trees=exchange.champion;
  if(twins){
    vector<pair<double,int>> combined=incumbent.history;
    for(auto &branch:branches)combined.insert(combined.end(),branch.history.begin(),branch.history.end());
    sort(combined.begin(),combined.end());incumbent.history.clear();
    for(auto row:combined)if(incumbent.history.empty() || row.second<incumbent.history.back().second)incumbent.history.push_back(row);
  }
  fprintf(stderr,"directWorkers=%d pilot=%d pilotEnd=%.3f joinAt=%.1f parentsByWorker",directWorkers,
          pilots[0]?pilots[0]->forecast:-1,pilotEnds[0],twins?joinAt:0.);
  for(int j=0;j<threads;j++)fprintf(stderr," %d",firstScores[j]);
  fputc('\n',stderr);
  for(int j=0;j<threads;j++)if(buildClock[j]>0){
    double &first=firstParent[(twins?j/2:j)%k];if(first==0 || buildClock[j]<first)first=buildClock[j];
  }
  if(incumbent.trees.empty())return 2;
  if(config.AUDITOTHER){
    // Emit the runner-up from an unchanged full isolation audit so that both
    // possible decisions can be scored by the external checker.
    if(!twins || raceCut!=119 || branches[0].champion.empty() || branches[1].champion.empty() ||
       config.TAILWORK || config.RS_SWEEPS)return 2;
    incumbent.trees=treeTotal(branches[0].champion)>treeTotal(branches[1].champion)?
        branches[0].champion:branches[1].champion;
  }
  Layout result;loadSnapshot(result,incumbent.trees);
  if(!checkedRoute(result))return 2;
  const int sweeps=clamp(config.RS_SWEEPS,0,100);
  if(sweeps){
    int before=result.score;
    region::sweep(stderr,result,threads,masterSeed,sweeps,gridLength(10),0);
    if(!checkedRoute(result) || result.score>before)return 2;
    int first=result.score;
    const int extra=clamp(config.RS_EXTRA,0,100);
    if(extra){
      region::sweep(stderr,result,threads,masterSeed^0x9e3779b97f4a7c15ULL,extra,0,2);
      if(!checkedRoute(result) || result.score>first)return 2;
    }
    fprintf(stderr,"regional before=%d first=%d after=%d\n",before,first,result.score);
  }
  int recordParent=result.score;
  if(config.CHAINFINISH){
    chainFinish(result,threads,clamp(config.CHAINFINISH,1,100));
    if(!checkedRoute(result))return 2;
  }
  int recordAfter=result.score;
  uint64_t recordOrder=1469598103934665603ULL;
  if(config.CHAINFINISH)for(int n=0;n<N;n++)for(auto [v,p]:result.trees[n]->edges)
    for(int i:{n,v,p+1})recordOrder=(recordOrder^uint32_t(i))*1099511628211ULL;
  if(config.ROOMFINISH){
    room::finish(result,threads);
    if(!checkedRoute(result))return 2;
  }
  array<int,5> accepted{};
  for(const auto &r:excursionData->excursionLog)
    for(size_t i=0;i<accepted.size();i++)accepted[i]+=r.kept[i];
  {extern void mvReport(); mvReport(); extern void phReport(); phReport();}
  fprintf(stderr,"hotAccepted cycle=%d exchange=%d rebuild=%d relayer=%d branch=%d\n",
          accepted[0],accepted[1],accepted[2],accepted[3],accepted[4]);
  if(twins)fprintf(stderr,"preJoin branch0=%d branch1=%d\n",
                   treeTotal(branches[0].champion),treeTotal(branches[1].champion));
  if(config.VACANCYWALK){vacancyWalk(result,threads);if(!checkedRoute(result))return 2;}
  const auto &fallback=result;
  if (!emit({result.trees, result.score})) return 1;
  fprintf(stderr,"parents");
  for(int i=0;i<k;i++)fprintf(stderr," %.3f",firstParent[i]);
  fprintf(stderr," lastBuilder=%.3f cycles=%zu",*max_element(exchangeData->constructionEnd.begin(),exchangeData->constructionEnd.end()),excursionData->excursionLog.size());
  int below=0,peak=0,landingDelta=0;
  for(auto &r:excursionData->excursionLog){below+=r.finish<r.start;peak=max(peak,r.peak-r.start);landingDelta+=r.finish-r.start;}
  fprintf(stderr," below=%d peak=%d sumLandingDelta=%d\n",below,peak,landingDelta);
  int crosses=0,mixes=0,wins=0,gain=0,dist=0;
  for(auto &m:exchangeData->measured){crosses+=m.crosses;mixes+=m.children;wins+=m.wins;gain+=m.gain;dist=max(dist,m.maxDistance);}
  int anchorWins=0,anchorGain=0;
  for(auto &m:exchangeData->measured){anchorWins+=m.anchorWins;anchorGain+=m.anchorGain;}
  fprintf(stderr,"landings anchorWins=%d anchorGain=%d ",anchorWins,anchorGain);
  fprintf(stderr,"paired=%d compatible=%d beatBoth=%d gain=%d maxNetDistance=%d\n",crosses,mixes,wins,gain,dist);
  for(int mode=0;mode<2;mode++){
    int count=0,raw=0,polished=0;for(int id=0;id<threads;id++){auto &s=crossoverCounters->linkData[id][mode];count+=s.trials;raw+=s.rawWins;polished+=s.finishWins;}
    fprintf(stderr,"%s trials=%d rawWins=%d refinedWins=%d\n",mode?"region":"band",count,raw,polished);
  }
  fprintf(stderr,"total %d trace",fallback.score);
  for(int t:{5,11,30,38,45,59,80,100,119}){
    int val=0;for(auto [at,score]:incumbent.history)if(at<=t)val=score;
    if(val && t<=end-start)fprintf(stderr," %d/%d",t,val);
  }
  fputc('\n',stderr);
  uint64_t work=0;for(auto &row:workSamples->samples)for(auto &e:row)work+=e.units;
  fprintf(stderr,"work=%llu\n",(unsigned long long)work);
  if(config.GROWMENU)fprintf(stderr,"growingPlan trials=%d wins=%d interior=%d predictedGain=%d\n",
      constructionCounters->coalescedTrials.load(),constructionCounters->coalescedWins.load(),constructionCounters->coalescedInterior.load(),constructionCounters->coalescedGain.load());
  Forest early=exchange.atEleven;
  for(auto &b:branches)Exchange::choose(early,b.atEleven);
  if(!early.empty()){
    Layout board;loadSnapshot(board,early);
    array<int,6> cells{};int planar=0,vias=0,away=0;
    for(int n=0;n<N;n++){
      vector<int> pins=nets[n].sink;pins.push_back(nets[n].root);
      int span=0;for(int a:pins)for(int b:pins)
        span=max(span,abs(px[a]-px[b])+abs(py[a]-py[b]));
      for(auto [v,p]:early[n]->edges){
        int z=pz[v];cells[z]++;
        if(p<0)continue;
        if(pz[p]!=z){vias+=board.load[v];continue;}
        planar+=board.load[v];
        if(dieLayer(z) && span>16 && envelopes[n].pinDistance[v%WH]>2)away+=board.load[v];
      }
    }
    fprintf(stderr,"early score=%d cells=",board.score);
    for(int z=0;z<L;z++)fprintf(stderr,"%s%d",z?",":"",cells[z]);
    fprintf(stderr," away=%d planar=%d vias=%d",away,planar,vias);
    if(twins)for(int b=0;b<2;b++){
      fprintf(stderr," branch%d=",b);
      for(int t:{11,16,30,59,119}){
        int score=0;for(auto [at,v]:branches[b].history)if(at<=t)score=v;
        fprintf(stderr,"%s%d",t==11?"":",",score);
      }
    }
    fprintf(stderr," pilot=%d,%d\n",pilots[0]?pilots[0]->forecast:-1,pilots[1]?pilots[1]->forecast:-1);
  }
  if(traceData->tOn){FILE*f=fopen(config.TRACE->c_str(),"wb");if(!f){perror("TRACE");return 3;}size_t tot=0;
    for(auto&b:traceData->tbuf){if(!b.empty())fwrite(b.data(),sizeof(TEv),b.size(),f);tot+=b.size();}
    fclose(f);fprintf(stderr,"trace events %zu (%zu bytes each)\n",tot,sizeof(TEv));}
  if(config.CHAINFINISH)fprintf(stderr,"recordPrefix regional=%d chain=%d final=%d ordered=%016llx\n",recordParent,recordAfter,result.score,(unsigned long long)recordOrder);
  if(config.MAKEROOM || config.ROOMFINISH)room::report();
  return 0;
}

int solve(const Case& input, Solution& solution) {
    return run(input, [&](Solution result) {
        solution = std::move(result);
        return true;
    });
}

int solveToFile(const Case& input, const std::string& path) {
    return run(input, [&](const Solution& result) {
        return writeLayout(path, input, result);
    });
}

} // namespace routing
