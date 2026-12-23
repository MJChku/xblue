// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/refine/move.hpp"
#include "routing/config/config.hpp"
#include "routing/core/geometry.hpp"
#include "routing/parallel/worker.hpp"
#include "routing/schedule/clock.hpp"

namespace routing {

int Worker::clearSoft(int n,Edges &proposal,vector<int>&path){
   ++softCalls;bool changed=false;
   for(int step=0;step<9;step++){
     int clash=-1,seen=0;
     for(auto [v,p]:proposal)if(a.owner[v]>=0 && rnd(++seen)==0)clash=v;
     if(clash<0)break;
     bool ok=false;
     for(int j=0;j<2 && !ok;j++){
       ++softTries;
       ok=solveBox(clash,config.SOFTSIDE+j*3+rnd(4),config.SOFTNODES,n,&proposal);
     }
     if(!ok)break;
     ++softBoxes;changed=true;
   }
   if(changed){
     path.clear();++lseq;
     for(auto [v,p]:proposal){locked[v]=lseq;path.push_back(v);}
   }
   return clearCorridor(n,path);
 }

bool Worker::transfer(int n){
   ++donorCalls;
   if(archive[n].empty())return false;
   auto old=a.trees[n];int before=a.score,root=nets[n].root;
   ++tubeEpoch;
   vector<int> core;
   auto include=[&](int v){if(tube[v]!=tubeEpoch){tube[v]=tubeEpoch;core.push_back(v);}};
   for(auto [v,p]:old->edges){include(v);oldWire[v]=tubeEpoch;}
   int samples=1+rnd(config.SAMPLES);
   for(int j=0;j<samples;j++){
     auto &t=archive[n][rnd(archive[n].size())];for(auto [v,p]:t->edges)include(v);
   }
   for(int k=0,steps=rnd(3);k<steps;k++){
     int end=core.size();for(int j=0;j<end;j++)for(int v:adj[core[j]])if(v>=0)include(v);
   }
   bool broad=rnd(100)<config.BROAD;
   int xmin=W,xmax=0,ymin=H,ymax=0;
   if(broad)for(auto [v,p]:old->edges){xmin=min(xmin,px[v]);xmax=max(xmax,px[v]);ymin=min(ymin,py[v]);ymax=max(ymax,py[v]);}
   int halo=2+rnd(8);
   int shovePrice=rnd(14),surcharge=rnd(7),wrongWay=rnd(12),priceVia=rnd(9);
   int zplane=rnd(2),preferOld=rnd(10);
   ++bseq;
   for(int attempt=0;attempt<4;attempt++){
     q.reset();q.push(root,-1,0,0);int todo=nets[n].sink.size();
     while(todo){
       int u=q.pop();if(u<0)break;
       if(terminal[u]==n && --todo==0)break;
       for(int j=0;j<6;j++){
         int k=(rotation+j)%6,v=rotatedSteps[u][j+rotation].to;
         if(v<0 || (tube[v]!=tubeEpoch && (!broad || px[v]<xmin-halo || px[v]>xmax+halo || py[v]<ymin-halo || py[v]>ymax+halo)) ||
            q.closed[v]==q.epoch || denied[v]==bseq ||
            (pin[v]>=0 && pin[v]!=n))continue;
         int m=a.owner[v],d=8*delay(u,v);
         if(m>=0 && m!=n){
           int pen=shovePrice*(1+estimate[v]/3+(!a.interior(v)?6:0))*max(1,a.load[v]);
           if(m==a.owner[u] && (a.parent[v]==u || a.parent[u]==v))pen=(pen+2)/3;
           d+=1+pen;
         }
         d+= (k>=4?priceVia:(k/2!=((pz[v]+zplane)%2))*wrongWay);
         if(oldWire[v]!=tubeEpoch)d+=preferOld;
         if(tube[v]!=tubeEpoch)d+=preferOld/3;
         if(k<4 && (pz[v]==0 || pz[v]==L-1))d+=surcharge;
         q.push(v,u,q.d[u]+d,0);
       }
     }
     if(todo)return false;
     ++lseq;locked[root]=lseq;Edges e{{root,-1}};vector<int> path{root};int activeScore=0;
     for(int t:nets[n].sink){
       size_t begin=e.size();
       for(int u=t;locked[u]!=lseq;u=q.par[u]){
         locked[u]=lseq;e.emplace_back(u,q.par[u]);path.push_back(u);
       }
       reverse(e.begin()+begin,e.end());
     }
     for(auto [v,p]:e){virtualDepth[v]=p<0?0:virtualDepth[p]+delay(v,p);if(terminal[v]==n)activeScore+=virtualDepth[v];}
     if(activeScore>=old->score)return false;
     active=n;save(n);a.remove(n);
     int failed=rnd(100)<config.SOFT?clearSoft(n,e,path):clearCorridor(n,path);
     if(failed<0){
       replace(n,move(e));
       if(a.score<before){++donorWins;donorGain+=before-a.score;return true;}
       int loss=0,bad=-1;for(int m:modified)if(m!=n && a.trees[m]->score-original[m]->score>loss){
         bad=m;loss=a.trees[m]->score-original[m]->score;
       }
       rollback();if(bad<0)return false;
       for(int v:path)if(a.owner[v]==bad){failed=v;break;}
     }else rollback();
     if(failed<0)return false;forbidCrossing(failed);
   }
   return false;
 }

const Move moves::transfer{[](Worker& w, const MoveTarget& t) {
    return w.transfer(t.net);
}};

} // namespace routing
