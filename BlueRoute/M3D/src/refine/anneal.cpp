// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/config/config.hpp"
#include "routing/core/geometry.hpp"
#include "routing/core/layout.hpp"
#include "routing/core/math.hpp"
#include "routing/core/verify.hpp"
#include "routing/parallel/incumbent.hpp"
#include "routing/parallel/team.hpp"
#include "routing/parallel/worker.hpp"
#include "routing/refine/anneal.hpp"
#include "routing/refine/compaction.hpp"
#include "routing/refine/descent.hpp"
#include "routing/refine/exchange_policy.hpp"
#include "routing/refine/push.hpp"
#include "routing/refine/transplant.hpp"
#include "routing/refine/weave.hpp"
#include "routing/schedule/clock.hpp"

namespace routing {

void restoreTrees(Layout &layout,const vector<Ptr> &snapshot){
 vector<int> changed;
 for(int n=0;n<N;n++)if(layout.trees[n]!=snapshot[n]){layout.remove(n);changed.push_back(n);}
 for(int n:changed)layout.put(n,snapshot[n]);
}

void annealPhase(Worker &w,double stop,bool keepLayer){
 AnnealCounts counts;int originalClear=w.clearanceRate,originalCut=w.cutClearRate;
 w.forget();if(!keepLayer)sync(w);w.building=false;
 DirectedPush push(w);
 double now=seconds(),cycleStart=now,nextShare=now+.09;
 int worker=omp_get_thread_num();
 const double period=max(.1,config.RESTARTMS*.001)*(.85+.3*(worker%4)/3.);
 const double high=max(0,config.HEAT.anneal)*(.55+.90*(worker%8)/7.);
 const int steps=gridLength(config.SHOVESTEPS),sideMax=clamp(config.MAXSIDE,16,32);
 vector<int> prefix((W+1)*(H+1));
 auto refreshMap=[&](){
   fill(prefix.begin(),prefix.end(),0);
   int lowest=*min_element(ld.begin(),ld.end());
   for(const auto &tree:w.a.trees)for(auto [v,p]:tree->edges)if(p>=0){
     int fee=pz[v]==pz[p]?2*(ld[pz[v]]-lowest):3;
     prefix[(py[v]+1)*(W+1)+px[v]+1]+=fee*max(1,w.a.load[v]);
   }
   for(int y=1;y<=H;y++){
     int row=0;for(int x=1;x<=W;x++){int i=y*(W+1)+x;row+=prefix[i];prefix[i]=row+prefix[i-W-1];}
   }
 };
 refreshMap();
 unique_ptr<CorridorCompactor> compactor;
 if(corridorEnabled)compactor=make_unique<CorridorCompactor>(w);
 int rawTries=0,rx=-1,ry=-1,focusSide=0;
 auto pickTeacher=[&](){
   w.tutorFee=w.rnd(4)?1+w.rnd(5):0;
   if(transplantData->parentsAtCut.empty() || !w.tutorFee){w.tutorFee=0;return;}
   const auto &parent=transplantData->parentsAtCut[w.rnd(transplantData->parentsAtCut.size())];
   fill(w.teacher.begin(),w.teacher.end(),-1);
   for(int n=0;n<N;n++)for(auto [v,p]:parent[n]->edges)w.teacher[v]=n;
 };
 pickTeacher();
 while((now=seconds())<stop){
   if(now>=nextShare){
     recombine(w,false);
     nextShare=now+.12;
   }
   if(now-cycleStart>=period){
     // Quench the current basin with independent exact branch and shove
     // descent. Its strongest compatible mutations can join the incumbent.
     double quench=min(stop,now+.001*config.QUENCHMS);
     w.tutorFee=0;
     refine(w,quench,true);
     if(w.a.score<incumbent.score)checkedRoute(w.a);
     pickTeacher();
     rx=ry=-1;
     now=seconds();
     if(now>=stop)break;
     vector<Ptr> champion;
     {champion=incumbent.trees;}
     if(!champion.empty())restoreTrees(w.a,champion);
     push.refresh();refreshMap();cycleStart=now;++counts.restarts;
   }
   int side=min({W,H,gridLength(16+4*w.rnd((sideMax-16)/4+1))});
   int x=0,y=0,best=-1;
   for(int j=0;j<5;j++){
     int xx=w.rnd(W-side+1),yy=w.rnd(H-side+1),i=yy*(W+1)+xx;
     int congestion=prefix[i+side*(W+1)+side]+prefix[i]-prefix[i+side]-prefix[i+side*(W+1)];
     int value=congestion*(5+w.rnd(6));
     if(value>best){x=xx;y=yy;best=value;}
   }
   if(rx>=0 && ++rawTries%config.CLUSTER){
     side=focusSide;
     x=clamp(rx+w.rnd(9)-4,0,W-side);
     y=clamp(ry+w.rnd(9)-4,0,H-side);
   }else{rx=x;ry=y;focusSide=side;}
   double temperature=high*routeExp(-2.5*(now-cycleStart)/period);
   w.credit=max(1,int((3.+temperature)*(.5+w.rnd(101)*.01)));
   if(compactor && config.COMPACTPCT>0 && w.rnd(100)<config.COMPACTPCT){
     bool changed=compactor->step(temperature);
     if(changed){
       push.refresh();
       if(w.a.score<incumbent.score)checkedRoute(w.a);
     }
     continue;
   }
   auto prior=w.a.trees;int before=w.a.score;
   ++counts.proposed;
   bool fieldApplied=false;
   if(w.rnd(100)<config.FIELDPCT){
     auto previous=push.excited;
     int field=2+w.rnd(3+int(temperature*.35));
     int lead=-1,rank=-1;
     for(int j=0;j<140;j++){
       int z=w.rnd(2)?w.rnd(min(2,L)):L-1-w.rnd(min(2,L));
       int v=z*WH+(y+w.rnd(side))*W+x+w.rnd(side);
       int n=w.a.owner[v],p=w.a.parent[v];
       if(n<0 || p<0 || pz[p]!=z)continue;
       int score=(1+ld[z]-ld[L/2])*(4+min(24,w.a.depth[v]-lower(nets[n].root,v)))*w.a.load[v]*(1+w.rnd(8));
       if(score>rank){rank=score;lead=v;}
     }
     if(lead>=0 && w.rnd(100)<config.XYFIELD){
       int dim=(px[lead]!=px[w.a.parent[lead]])?1:0;
       w.forcedAnchor=lead;
       push.planeSwap(x,y,side,2*field,dim,lead);
     }else push.planeSwap(x,y,side,field);
     fieldApplied=push.excited!=previous;
   }
   bool group=w.forcedAnchor>=0 || w.rnd(100)<config.GROUPPCT;
   bool changed=!w.bids.empty() && w.rnd(100)<config.BIDRATE?w.tryBid(temperature):group?w.corridorGroup(x,y,side,temperature):
            w.solveBox((y+side/2)*W+x+side/2,side,0,-1,nullptr,x,y,true);
   w.forcedAnchor=-1;
   if(!changed && !fieldApplied)continue;
   if(fieldApplied){
     w.windowOwners.clear();
     for(int n=0;n<N;n++)if(w.a.trees[n]!=prior[n])w.windowOwners.push_back(n);
   }
   ++counts.rebuilt;int raw=w.a.score;
   if(raw<incumbent.score)checkedRoute(w.a);
   push.refresh();push.patchNets=&w.windowOwners;
   for(int i=0;i<steps && (i%8 || seconds()<stop);i++)push.attempt();
   // Re-settle neighbouring branches after the track assignment changes.
   // Only this composite proposal passes through the Metropolis filter.
   int maze=config.SETTLEMAZE;
   w.threshold=0;w.bias=0;w.wrong=0;w.joint=1;w.recursive=1;
   w.share=8;w.radius=6+w.rnd(8);w.shove=10+w.rnd(30);w.groupDeadline=0;
   for(int i=0;i<maze && !w.windowOwners.empty() && seconds()<stop;i++){
     int n=w.windowOwners[w.rnd(w.windowOwners.size())],v=nets[n].sink[w.rnd(nets[n].sink.size())];
     w.rotation=w.rnd(6);w.noise=w.rng();w.jitter=w.rnd(3);w.secondOrder=w.rnd(2);
     int prev=w.a.score;bool fit;
     if(!w.rnd(6))fit=w.rebuild(n,true);
     else if(!w.rnd(4))fit=w.relayer(n);
     else fit=w.branch(n,v,true,4,true);
     if(fit){if(w.a.score<=prev)w.forget();else w.rollback();}
   }
   if(maze)push.refresh();
   push.patchNets=nullptr;
   int delta=w.a.score-before;counts.settled+=raw-w.a.score;
   if(delta<=0 || (temperature>0 && generate_canonical<double,32>(w.rng)<routeExp(-delta/temperature))){
     counts.owners+=w.windowOwners.size();++counts.accepted;
     if(delta>0){++counts.up;counts.upCost+=delta;counts.upMax=max(counts.upMax,(long long)delta);}
     else if(delta<0)++counts.down;else ++counts.equal;
     if(w.a.score<incumbent.score)checkedRoute(w.a);
   }else{
     restoreTrees(w.a,prior);push.refresh();
   }
 }
 w.tutorFee=0;w.clearanceRate=originalClear;w.cutClearRate=originalCut;
 recombine(w,false);
 #pragma omp critical(anneal_counts)
 {annealCounters->bidTrials+=w.bidCalls;annealCounters->bidWins+=w.bidFits;annealCounters->bidNet+=w.bidSaved;w.bidCalls=w.bidFits=w.bidSaved=0;annealCounters->allAnneal.add(counts);annealCounters->corridorTrials+=w.groupsTried;annealCounters->groupFits+=w.groupsFit;annealCounters->leadFits+=w.leadFit;annealCounters->fieldChanges+=push.excited;annealCounters->fieldPorts+=push.excitedPorts;}
}

} // namespace routing
