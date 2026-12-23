// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/refine/move.hpp"
#include "routing/config/config.hpp"
#include "routing/core/geometry.hpp"
#include "routing/parallel/leases.hpp"
#include "routing/parallel/team.hpp"
#include "routing/parallel/worker.hpp"
#include "routing/refine/exchange_policy.hpp"
#include "routing/refine/push.hpp"
#include "routing/refine/weave.hpp"
#include "routing/schedule/clock.hpp"

namespace routing {

void DirectedPush::clearNet(int n){
   if(!cached[n])return;
   if(recent[n].size()<12)recent[n].push_back(cached[n]);else recent[n][w.rnd(12)]=cached[n];
   for(auto &x:axes){
     for(auto [v,p]:cached[n]->edges){x.site[v]=-1;x.edge[v]=-1;}
     for(int id:x.netGroups[n])x.freeG.push_back(id);
     for(int id:x.netPorts[n])x.freeP.push_back(id);
     x.netGroups[n].clear();x.netPorts[n].clear();
   }
 }

void DirectedPush::buildNet(int n){
   cached[n]=a.trees[n];
   if(landings){
     for(auto [v,p]:cached[n]->edges)a.load[v]=(*landings)[v];
     for(auto it=cached[n]->edges.rbegin();it!=cached[n]->edges.rend();++it)if(it->second>=0)a.load[it->second]+=a.load[it->first];
   }
   exposed[n].clear();
   for(auto [v,p]:cached[n]->edges)if(p>=0 && pz[v]==pz[p] && (pz[v]==0 || pz[v]==L-1))exposed[n].push_back(v);
   for(int i=0;i<3;i++){
     auto &x=axes[i];
     for(auto [v,p]:cached[n]->edges){
       int t=coord(v,i),g=-1;
       if(p>=0 && coord(p,i)!=t){
         g=x.site[p];auto &s=x.group[g];s.lo=min(s.lo,t);s.hi=max(s.hi,t);
       }else{
         if(x.freeG.empty()){g=x.group.size();x.group.emplace_back();}
         else{g=x.freeG.back();x.freeG.pop_back();}
         auto &s=x.group[g];s.ports.clear();s.net=n;s.base=v-t*x.stride;
         s.lo=s.hi=t;s.entry=v;s.up=p;s.input=-1;
         x.netGroups[n].push_back(g);
         if(p>=0){
           int id;
           if(x.freeP.empty()){id=x.port.size();x.port.emplace_back();}
           else{id=x.freeP.back();x.freeP.pop_back();}
           x.port[id]={v,t,t,{g,x.site[p]}};
           s.input=id;x.edge[v]=id;x.netPorts[n].push_back(id);
           x.group[x.site[p]].ports.emplace_back(id,a.load[v]);
         }
       }
       x.site[v]=g;
       int stop=landings?(*landings)[v]:int(terminal[v]==n);if(stop>0)x.group[g].ports.emplace_back(-1-t,stop);
     }
   }
 }

bool DirectedPush::setPort(int id,int val,int dep){
   if(pos(id)>=val)return true;
   if(id<0 || (bandLimit && (dep>bandLimit || val-signedPos(ax->port[id].old)>3)))return false;
   auto &p=ax->port[id];
   if(portMark[id]!=epoch){portMark[id]=epoch;ports.push_back(id);}
   ++stats.portUpdates;p.at=val;
   for(int g:p.group){
     touch(g,dep);
     if(val<=front[g])continue;
     auto &s=ax->group[g];
     for(int t=front[g]+1;t<=val;t++){
       int v=s.base+signedPos(t)*ax->stride;
       if((pressureAuction?reserved[v]==market:pathMark[v]==epoch) && !advance(g,t+1,dep+1))return false;
       int h=ax->site[v];
       if(h<0 || h==g)continue;
       if(ax->group[h].net==seed){if(partial || dropMark[v]!=epoch)return false;continue;}
       if(!advance(h,val+1,dep+1))return false;
     }
     front[g]=val;
     if(rigid && s.net!=seed && s.ports.size()==1 && s.input>=0 &&
        s.lo==s.hi && dep<=extent && (int)touched.size()<area/2){
       int other=s.input==id?s.ports[0].first:s.input;
       if(other>=0 && pos(other)<val &&
          !advance(g,val,dep))return false;
     }
   }
   return true;
 }

bool DirectedPush::solve(){
   touched.clear();ports.clear();queue.clear();netsTouched.clear();scan=0;
   for(int v:route){
     int g=ax->site[v];
     if(g<0 || ax->group[g].net==seed || (focus>=0 && ax->group[g].net!=focus))continue;
     if(!advance(g,signedPos(coord(v,axis))+1,1))return false;
   }
   for(size_t i=0;i<requestPorts.size();i++)
     if(!setPort(requestPorts[i],requestLevels[i],1))return false;
   while(scan<(int)queue.size()){
     int g=queue[scan++];auto &s=ax->group[g];int at=back[g],dep=level[g];
     ++stats.steps;
     int input=s.input<0?-1-coord(s.entry,axis):s.input;
     if(!setPort(input,at,dep))return false;
     for(auto [id,weight]:s.ports)if(!setPort(id,at,dep))return false;
   }
   return true;
 }

 // Sum root-to-port lengths times the number of sinks through each port.
 // The perpendicular contribution changes only when the chosen axis is Z.
int DirectedPush::collateral(){
   int delta=0;
   for(int g:touched){
     auto &s=ax->group[g];int in=s.input<0?-1-coord(s.entry,axis):s.input;
     int was=coord(s.entry,axis),now=signedPos(pos(in));
     int unit=axis==2?via:ld[pz[s.entry]];
     for(auto [id,weight]:s.ports){
       int t=id<0?-1-id:ax->port[id].old;
       delta+=weight*unit*(abs(signedPos(pos(id))-now)-abs(t-was));
     }
   }
   if(axis==2)for(int id:ports){
     auto &p=ax->port[id];delta+=a.load[p.child]*(ld[signedPos(p.at)]-ld[p.old]);
   }
   return delta;
 }

bool DirectedPush::commit(int expected){
   vector<pair<int,Edges>> edits;
   if(seed>=0 && !partial){
   Edges root;int stub=old.front();
   if(loV!=stub){
     while(stub>=0 && stub!=loV && a.interior(stub)){dropMark[stub]=epoch;stub=a.parent[stub];}
   }
   for(auto [v,p]:a.trees[seed]->edges){
     if(v==hiV){for(int i=1;i<(int)route.size();i++)root.emplace_back(route[i],route[i-1]);}
     else if(dropMark[v]!=epoch)root.emplace_back(v,p);
   }
   edits.emplace_back(seed,move(root));
   }
   for(int n:netsTouched){
     Edges e;
     for(auto [v,p]:a.trees[n]->edges){
       int g=ax->site[v];
       if(groupMark[g]!=epoch){e.emplace_back(v,p);continue;}
       auto &s=ax->group[g];if(v!=s.entry)continue;
       int t=s.input<0?coord(v,axis):signedPos(pos(s.input)),lo=t,hi=t;
       for(auto [id,weight]:s.ports){int q=signedPos(pos(id));lo=min(lo,q);hi=max(hi,q);}
       int offset=(t-coord(v,axis))*ax->stride;
       e.emplace_back(v+offset,p<0?-1:p+offset);
       for(int j=t;j<hi;j++)e.emplace_back(s.base+(j+1)*ax->stride,s.base+j*ax->stride);
       for(int j=t;j>lo;j--)e.emplace_back(s.base+(j-1)*ax->stride,s.base+j*ax->stride);
     }
     edits.emplace_back(n,move(e));
   }
   // Check the sparse footprint against retained nets before publishing it.
   for(auto &it:edits){
     for(auto [v,p]:it.second){
       if(v<0 || v>=V || editTag[v]==epoch || (pin[v]>=0 && pin[v]!=it.first) ||
          (a.owner[v]>=0 && a.owner[v]!=seed && netTag[a.owner[v]]!=epoch))return false;
       editTag[v]=epoch;editNet[v]=it.first;editParent[v]=p;
     }
   }
   for(auto &it:edits){
     int n=it.first,r=nets[n].root;
     if(editTag[r]!=epoch || editParent[r]!=-1)return false;
     for(int v:nets[n].sink)if(editTag[v]!=epoch || editNet[v]!=n)return false;
     checkQueue.clear();checkQueue.push_back(r);
     for(size_t i=0;i<checkQueue.size();i++){
       int v=checkQueue[i];for(int u:adj[v])
         if(u>=0 && editTag[u]==epoch && editNet[u]==n && editParent[u]==v)checkQueue.push_back(u);
     }
     if(checkQueue.size()!=it.second.size())return false;
   }
   if(partial)for(auto &it:edits)if(!saved[it.first]){
     saved[it.first]=a.trees[it.first];savedNets.push_back(it.first);
   }
   int before=a.score;
   for(auto &it:edits){w.save(it.first);a.remove(it.first);}
   for(auto &it:edits)w.replace(it.first,move(it.second));
   MoveTrial trial(w,before,true);
   if(trial.delta()!=expected){trial.reject();return false;}
   if(!partial && !isCut && !ports.empty()){
     int depth=0;for(int g:touched)depth=max(depth,level[g]);
     ++stats.traceCount;stats.traceLevel+=depth;stats.traceWidth+=netsTouched.size();stats.tracePorts+=ports.size();
     stats.traceMaxD=max(stats.traceMaxD,depth);stats.traceMaxW=max(stats.traceMaxW,(int)netsTouched.size());
   }
   stats.wins+=!partial;
   if(!partial && !ports.empty()){
     ++stats.acceptedBundles;stats.acceptedSteps+=ports.size();stats.acceptedWidth+=netsTouched.size();
     int dep=0;for(int g:touched)dep=max(dep,level[g]);stats.acceptedDepth+=dep;
   }
   trial.apply();refresh();return true;
 }

int DirectedPush::choose(){
   if(patchNets && !patchNets->empty())return (*patchNets)[w.rnd(patchNets->size())];
   int n=w.rnd(N),best=-1;
   for(int i=0;i<4;i++){
     int m=w.rnd(N);
     int excess=a.trees[m]->score;
     for(int v:nets[m].sink)excess-=lower(nets[m].root,v);
     int val=(1+w.rnd(8))*(excess+int(exposed[m].size())*2)/(1+(int)nets[m].sink.size()/2);
     if(val>best){n=m;best=val;}
   }
   return n;
 }

void DirectedPush::attempt(){
   requestPorts.clear();requestLevels.clear();
   if(!landings && loomRate && !w.rnd(loomRate)){layerStrip();return;}
   if(!landings && permRate && !w.rnd(permRate)){planeSwap();return;}
   if(!landings && liftRate && !w.rnd(liftRate)){layerLift();return;}
   if(forestRate && !w.rnd(forestRate)){tryTree();return;}
   if(elasticRate && !w.rnd(elasticRate)){
     int n=choose();++waveGen;int dim=w.rnd(2)?2:w.rnd(2);
     auto t=elastic(n,dim,{},w.rnd(3)?8+w.rnd(55):3000000,0);
     if(t && t->score<a.trees[n]->score)wave({n,a.trees[n],t});
     return;
   }
   if(!w.rnd(65)){
     int n=choose();auto &entries=w.archive[n];
     if(!entries.empty()){
       auto ptr=entries[w.rnd(entries.size())];exchange({n,a.trees[n],ptr});
     }
     return;
   }
   if(autorate && !w.rnd(autorate)){
     axis=w.rnd(2)?2:w.rnd(2);smooth(choose(),0,false);return;
   }
   if(w.rnd(100)<settingPull){pull();return;}
   rigid=w.rnd(5)==0;extent=1+w.rnd(5);
   requestPorts.clear();requestLevels.clear();
   int gain=0;if(!proposal(gain))return;
   int first=w.rnd(6);
   for(int d=0;d<6;d++){
     ++epoch;axis=((first+d)%6)/2;sign=((first+d)&1)?1:-1;ax=&axes[axis];
     for(size_t i=1;i+1<old.size();i++)dropMark[old[i]]=epoch;
     for(int v:route){
       if(pathMark[v]==epoch)return;
       if(v!=loV && v!=hiV && ((pin[v]>=0) || (a.owner[v]==seed && dropMark[v]!=epoch)))return;
       pathMark[v]=epoch;
     }
     ++stats.attempts;
     if(!solve())continue;
     ++stats.closed;int depth=0;for(int g:touched)depth=max(depth,level[g]);
     stats.levelSum+=depth;stats.widthSum+=netsTouched.size();
     stats.maxLevel=max(stats.maxLevel,depth);stats.maxWidth=max(stats.maxWidth,(int)netsTouched.size());
     int change=collateral()-gain;
     if(change<0 && commit(change))return;
     if(touched.empty())return;
   }
   if(w.rnd(100)<48){
     auto b=makeBid();if(wave(b))return;
     if(w.rnd(3)==0){
       int forbidden=-1,count=0;
       for(int v:route)if(a.owner[v]>=0 && a.owner[v]!=seed && !w.rnd(++count))forbidden=a.owner[v];
       if(forbidden>=0 && stripPath(gain,forbidden)){auto alt=makeBid();if(wave(alt)){++stripWins;return;}}
     }
     if(w.rnd(2))exchange(b);return;
   }
   if(w.rnd(100)<35 && zipper(gain))return;
   if(targetrate && !w.rnd(targetrate)){
     axis=w.rnd(3);if(smooth(seed,gain,true))return;
   }
   if(w.rnd(100)<35)mixed(gain);
 }

void pushPhase(Worker &w,double stop){
 // Spend the opening fraction of each push phase testing crossings while
 // more legal alternative tracks are still available to the blocking tree.
 if(exchangeEnabled && (role==1 || role==2)){
   double until=min(stop,seconds()+.001*config.PULSEMS);
   vector<int> picks;
   while(seconds()<until){
     sync(w);w.forget();picks.clear();
     for(int n=0;n<N;n++)picks.push_back(n);
     shuffle(picks.begin(),picks.end(),w.rng);
     vector<int> merit(N);
     for(int n:picks){
       int d=w.a.trees[n]->score;
       for(int t:nets[n].sink)d-=lower(t,nets[n].root);
       merit[n]=d*(5+w.rnd(20));
     }
     stable_sort(picks.begin(),picks.end(),[&](int a,int b){return merit[a]>merit[b];});
     for(int j=0;j<min(24,N) && seconds()<until;j++){
       if(w.exchangeTrack(picks[j],until,config.REPAIRWAVE)){
         if(publish(w)){w.forget();}else{w.rollback();break;}
       }
     }
   }
 }

 sync(w);DirectedPush engine(w);int loop=0;
 while(seconds()<stop){
   for(int i=0;i<256 && (i%8 || seconds()<stop);i++)engine.attempt();
   if(++loop%5==0){recombine(w,true);engine.refresh();}
 }
 recombine(w,false);engine.stats.spTry=engine.springTries;engine.stats.spWin=engine.springWins;engine.stats.spGain=engine.springGain;engine.stats.spPeak=engine.peakAcceptedWidth;engine.stats.forest=engine.newPlans;engine.stats.forestWin=engine.newFits;engine.stats.wTry=engine.waveCalls;engine.stats.wFit=engine.waveFits;engine.stats.wBoard=engine.waveBoards;engine.stats.wShifts=engine.waveShifts;engine.stats.exTry=engine.groupPushTry;engine.stats.exWin=engine.groupPushWin;engine.stats.exN=engine.groupBuyers;engine.stats.exGain=engine.groupGain;engine.stats.zipT=engine.zipCalls;engine.stats.zipA=engine.zipWins;engine.stats.zipU=engine.zipSteps;engine.stats.cuts=engine.graphTries;engine.stats.cutWins=engine.graphWins;
 #pragma omp critical(push_counts)
 {pushCounters->globalPush.add(engine.stats);pushCounters->ongoingLift.add(engine.liftStats);pushCounters->loomAll+=engine.loomGain;pushCounters->loomFits+=engine.loomWins;pushCounters->loomCalls+=engine.loomTries;pushCounters->swapWins+=engine.permWins;pushCounters->swapGain+=engine.permGain;}
}

} // namespace routing
