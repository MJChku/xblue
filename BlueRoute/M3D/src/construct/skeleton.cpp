// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/config/config.hpp"
#include "routing/construct/planning.hpp"
#include "routing/construct/scaffold.hpp"
#include "routing/construct/skeleton.hpp"
#include "routing/core/geometry.hpp"
#include "routing/core/layout.hpp"
#include "routing/core/math.hpp"
#include "routing/refine/compaction.hpp"
#include "routing/refine/exchange_policy.hpp"
#include "routing/schedule/clock.hpp"
#include "routing/search/cut.hpp"

namespace routing {

 // Complete a disposable copy using disjoint paths. Its score measures what
 // can fit simultaneously, and its paths remain candidate choices on replay.
int SkeletonBuilder::scout(Scaffold &out,const vector<double> &rank,int id){
   Layout base=a;
   struct Job{double key;int net,target;};
   vector<Job> jobs;
   for(int n=0;n<N;n++)for(int t:nets[n].sink)if(a.owner[t]!=n){
     int distance=lower(nets[n].root,t),attach=distance;
     for(auto [v,p]:a.trees[n]->edges)attach=min(attach,lower(v,t));
     double urgency=1+.16*routeLog(1+rank[n]);

     double key=urgency*(12+attach)*(.7+.006*rnd(100));
     jobs.push_back({key,n,t});
   }
   sort(jobs.begin(),jobs.end(),[](const Job &x,const Job &y){return x.key<y.key;});
   vector<int> path;
   for(auto job:jobs){
     int n=job.net,t=job.target;if(a.owner[t]==n)continue;
     ++sseq;++rseq;++bseq;
     if(!attachPath(n,t,1,false,path))continue;
     Edges e=a.trees[n]->edges;
     for(size_t j=1;j<path.size();j++)e.emplace_back(path[j],path[j-1]);
     replace(n,move(e));forget();
   }
   int score=0;
   for(int n=0;n<N;n++)for(int t:nets[n].sink){
     int ideal=lower(nets[n].root,t);
     if(a.owner[t]==n){
       out.pilotSinks.push_back(t);
       int d=a.depth[t];
       score+=4*min(d,ideal+100)+max(0,d-ideal-100);
     }else score+=4*(ideal+125);
   }
   sort(out.pilotSinks.begin(),out.pilotSinks.end());
   out.pilot=a.trees;
   out.pilotDepth.assign(V,-1);
   for(int v:out.pilotSinks)out.pilotDepth[v]=a.depth[v];
   a=move(base);
   return score;
 }

int SkeletonBuilder::forecastScaffold(){
   vector<int> usage(V);int estimate=0;
   for(int n=0;n<N;n++)for(int t:nets[n].sink){
     if(a.owner[t]==n){estimate+=4*a.depth[t];continue;}
     q.reset();
     for(auto [v,p]:a.trees[n]->edges)q.push(v,-1,4*a.depth[v],4*lower(v,t));
     int u;
     while((u=q.pop())>=0 && u!=t){
       for(int j=0;j<6;j++){
         int v=adj[u][j];if(v<0 || q.closed[v]==q.epoch || excluded(v,n) || a.owner[v]>=0)continue;
         int step=4*delay(u,v)+(j<4 && !accessLayer(pz[u]) && dirPlan[pz[u]]!=j/2?5:0)+(j<4 && dieLayer(pz[u])?surface/4:0);
         q.push(v,u,q.d[u]+step,4*lower(v,t));
       }
     }
     if(u<0){estimate+=4*lower(nets[n].root,t)+900;continue;}
     int v=t;
     while(q.par[v]>=0){++usage[v];estimate+=4*delay(v,q.par[v]);v=q.par[v];}
     estimate+=4*a.depth[v];
   }
   for(int count:usage)if(count>=2)estimate+=4*(count-1);
   return estimate;
 }

 // Buy an early route only if it saves delay against a disjoint pilot.
 // Price every moved trunk at its original downstream exit loads. A missing
 // exit invalidates the offer, so all outstanding twigs retain their ports.
bool SkeletonBuilder::construct(int id,double limit){
   geom=config.GEOMETRY;boxWeight=config.OUTBOX;viaWeight=config.VIASTART;sideWeight=config.OUTERBIAS;
   steerCore=config.STEERCORE && (id%4!=0);
   bool expensive=(forcePilot || WH<7000 || id%3==2);
   if(expensive && config.FOCUS && id%8!=0)id=19+20*(id%3);
   if(replay){expensive=true;id=replay->mode;}
   vector<int> order(N);iota(order.begin(),order.end(),0);
   vector<double> rank(N);
   for(int n:order){
     const auto &net=nets[n];
     int far=0;for(int t:net.sink)far=max(far,lower(net.root,t));
     double noise=.8+.4*rnd(1000)/1000.;
     double importance=routePow(net.sink.size(),.55+.23*(id%6));
     double ex=config.ORDEXP.automatic==-999?((id/2)%5-1)*.23:config.ORDEXP.exponent/100.;
     rank[n]=noise*routePow(far,ex)/(importance*(1+.003*envelopes[n].overlap));
     replace(n,{{net.root,-1}});forget();
   }
   for(int n:order)rank[n]*=promotion[n];
   if(!parentOrder.empty()){
     int wiggle=2+rnd(10);
     for(int j=0;j<N;j++){
       int n=parentOrder[j];
       rank[n]=(N+j+int(rnd(2*wiggle+1))-wiggle)*promotion[n];
     }
     // Search net permutations across fresh constructions. Promote a few
     // costly nets in the next ordering; routing-resource prices stay fixed.
     int promoted=2+rnd(10);
     for(int h=0;h<promoted;h++){
       int n=rnd(N);
       for(int k=0;k<4;k++){int m=rnd(N);if(regret[m]>regret[n])n=m;}
       rank[n]-=N*(.1+.7*rnd(1000)/1000.);
     }
   }
   if(replay)rank=replay->rank;
   sort(order.begin(),order.end(),[&](int i,int j){return rank[i]<rank[j];});
   orderUsed=order;
   vector<pair<int,int>> todo;
   phase=id%2;wrong=18+8*(id%6);share=4+id%4;shove=96;radius=5;
   pressure=2+id%6*3;wire=4+id%5*6;viaExtra=10+id%5*12;
   surface=16+id%4*16;access=(id%5)*5;
   for(int z=0;z<L;z++)dirPlan[z]=(z+phase)%2;
   if(id%5<2){dirPlan[1]=dirPlan[2];dirPlan[L-2]=dirPlan[L-3];}
   mode=(id/3)%6;
   protect=mode?2+id%5:0;
   if(mode){
     wrong=12+id%7*9; pressure=2+(id/2)%8*3;
     viaExtra=(id%4)*8; wire=3+id%5*4;surface=28+id%5*10;
   }
   surface=56+16*(id%4);
   prepareGuide();fill(stemOwner.begin(),stemOwner.end(),-1);
   // Reserve the load-bearing pieces first. Leaves are scheduled separately,
   // so a high-fanout net's unit-load twigs need not preempt every two-pin net.
   vector<Ptr> skeleton(N);
   if(expensive && config.CORE){
     int retained=0;
     if(replay){
       for(int n=0;n<N;n++){a.remove(n);a.put(n,replay->partial[n]);}
       gates=replay->gates;gateRoutes=replay->gateRoutes;
       skeleton=replay->complete;stemOwner=replay->stemOwner;stemLoad=replay->stemLoad;
     }else{
     fill(crossing.begin(),crossing.end(),0);
     planArms();
     auto stems=order;
     const int probes=forcePilot?clamp(config.PROBES,0,4):0;
     const int options=probes?2:1;
     vector<Forecast> forecasts;
     for(size_t pos=0;pos<stems.size();pos++){
       int n=stems[pos],firstScore=INT_MAX;
       if(probes){
         forecasts.clear();vector<tuple<int,int,int>> candidates;
         const auto &env=envelopes[n];
         // Probe pending connections whose input rectangles overlap this net.
         // Prefer the endpoints least able to move a crossing sideways.
         for(size_t j=pos+1;j<stems.size();j++){
           int m=stems[j],root=nets[m].root;
           for(int t:nets[m].sink){
             int x0=min(px[t],px[root]),x1=max(px[t],px[root]);
             int y0=min(py[t],py[root]),y1=max(py[t],py[root]);
             int x=min(env.x1,x1)-max(env.x0,x0)+1;
             int y=min(env.y1,y1)-max(env.y0,y0)+1;
             if(x<=0 || y<=0)continue;
             int narrow=min(x1-x0,y1-y0);
             int value=64*(x+y)/(3+narrow);
             candidates.emplace_back(-value,m,t);
           }
         }
         sort(candidates.begin(),candidates.end());
         for(auto [key,m,t]:candidates){
           if(any_of(forecasts.begin(),forecasts.end(),[&](const Forecast &f){return f.n==m;}))continue;
           forecasts.push_back(forecast(m,t));
           if(int(forecasts.size())==probes)break;
         }
       }
       auto initial=a.trees[n];Ptr bestCore;
       vector<int> bestLoads;
       vector<pair<int,Forecast>> updates;
       int bestCost=100000000,tail=4+rnd(23);

       for(int trial=0;trial<options;trial++){
         a.remove(n);a.put(n,initial);
         reverseEmbedding=trial>0;
         bool embedded=embed(n,id,false);reverseEmbedding=false;
         if(!embedded)continue;
         auto full=a.trees[n];forget();
         if(!trial)firstScore=full->score;
         const auto &box=envelopes[n];
         int allowance=2+min(10,(box.x1-box.x0+box.y1-box.y0)/16);
         if(trial && firstScore<INT_MAX && full->score>firstScore+allowance)continue;
         Edges e;vector<int> loads;
         for(auto [v,p]:full->edges){
           // Delay past the last shared stem controls the reserved twig exits.
           local[v]=(p<0 || a.load[v]>=2)?0:local[p]+delay(v,p);
           if(local[v]<=tail && (a.load[v]>1 || p<0 ||
              (a.depth[v]-local[v]>0) || local[v]<=3+id%4)){e.emplace_back(v,p);loads.push_back(a.load[v]);}
         }
         replace(n,move(e));forget();
         int cost=4*full->score;
         vector<pair<int,Forecast>> changes;
         for(int k=0;k<(int)forecasts.size();k++){
           const auto &f=forecasts[k];bool hit=false;
           for(int v:f.path)if(a.owner[v]==n){hit=true;break;}
           if(!hit)continue;
           auto next=forecast(f.n,f.t);
           cost+=3*clamp(next.physical-f.physical,0,40);
           changes.emplace_back(k,move(next));
         }
         if(cost<bestCost){
           bestCost=cost;bestCore=a.trees[n];skeleton[n]=full;
           bestLoads=move(loads);updates=move(changes);
         }
         if(seconds()>limit)return false;
       }
       a.remove(n);a.put(n,bestCore?bestCore:initial);
       if(bestCore){
         retained+=bestCore->edges.size();
         for(size_t k=0;k<bestLoads.size();k++){int v=bestCore->edges[k].first;stemOwner[v]=n;stemLoad[v]=bestLoads[k];}
         for(auto &update:updates)forecasts[update.first]=move(update.second);
       }
     }
     }
     if(capture){
       capture->gates=gates;capture->gateRoutes=gateRoutes;
       capture->mode=id;capture->rank=rank;
       capture->partial=a.trees;capture->complete=skeleton;
       capture->stemOwner=stemOwner;capture->stemLoad=stemLoad;
       capture->forecast=scout(*capture,rank,id);int cells=0;
       for(auto &p:a.trees)for(auto [v,par]:p->edges)if(par>=0)cells+=cellRent[v];
       capture->forecast+=cells/config.GRADE;return true;
     }

     if(config.TWIG)for(int wave=0;wave<(stagedFinish?config.SEEDWAVES:config.WAVES);wave++)packTwigs(order,skeleton,id,limit,wave);
     fill(gates.begin(),gates.end(),-1);
     // Remaining work is one-sink attachments. Medium-fanout nets can now
     // compete with the unit-load twigs without displacing protected cores.
     for(int n:order)if(skeleton[n])rank[n]*=1.+(id%4)*.7;
     sort(order.begin(),order.end(),[&](int i,int j){return rank[i]<rank[j];});
     if(config.DETAIL)fprintf(stderr,"skeleton %d %d\n",id,retained);
   }
   if(stagedFinish)return true;
   for(int n:order){
     if(expensive && !skeleton[n] && config.EMBED && id%5!=0 && embed(n,id,false)){forget();continue;}
     if(mode){
       int fan=nets[n].sink.size();
       share=5+id%3;
       shove=65+id%5*15;
     }
     if(id%7==6 || mode==2 || mode==4)for(auto g:plans[n]){
       int v=waypoint(n,g);if(v<0 || a.owner[v]==n)continue;
       importance=g.weight;
       if(branch(n,v,id%3!=0,3,false))forget();
     }
     importance=1;
     vector<int> s=nets[n].sink;
     sort(s.begin(),s.end(),[&](int i,int j){return lower(i,nets[n].root)>lower(j,nets[n].root);});
     if(id%3==1)reverse(s.begin(),s.end());
     for(int t:s){
       if(a.owner[t]==n)continue;
       auto retained=corridorEnabled?a.trees[n]:Ptr{};
       if(!branch(n,t,id%3!=0,id%3!=0?4:1,false))todo.emplace_back(n,t);
       else{forget();if(corridorEnabled)pullFreshBranch(repairWorker,a,n,t,limit,retained);}
     }
     if(seconds()>limit)return false;
   }
   for(int round=0;round<4 && !todo.empty();++round){
     vector<pair<int,int>> still;
     for(auto [n,t]:todo){
       if(a.owner[t]==n)continue;
       shove=16+round*10;radius=5+round*2;
       if(!branch(n,t,true,16,false))still.emplace_back(n,t);else forget();
       if(seconds()>limit)return false;
     }
     todo=move(still);
   }
   if(config.REPAIR && !todo.empty() && todo.size()<=size_t(max(16,N/8))){
     building=false;recursive=1;
     for(int pass=0;pass<3 && !todo.empty();pass++){
       vector<pair<int,int>> still;
       for(auto [n,t]:todo){
         if(a.owner[t]==n)continue;
         wrong=pass*2;shove=8+pass*16;radius=8+pass*3;share=5+pass;
         if(branch(n,t,true,12,false))forget();else still.emplace_back(n,t);
         if(seconds()>limit){recursive=0;return false;}
       }
       todo=move(still);
     }
     recursive=0;
   }
   if(config.DETAIL && !todo.empty())fprintf(stderr,"incomplete %d %zu score %d\n",id,todo.size(),a.score);
   for(int n:order){prune(n);forget();}
   for(auto [n,t]:todo)promotion[n]*=.17;
   building=false;return todo.empty();
 }

} // namespace routing
