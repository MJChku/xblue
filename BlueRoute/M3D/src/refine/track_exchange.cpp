// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/refine/move.hpp"
#include "routing/core/geometry.hpp"
#include "routing/parallel/worker.hpp"
#include "routing/refine/exchange_policy.hpp"
#include "routing/schedule/clock.hpp"

namespace routing {

bool Worker::exchangeTrack(int n,double deadline,bool fast){
   int root=nets[n].root,target=-1,rank=0;
   for(int t:nets[n].sink){
     int merit=(a.depth[t]-lower(root,t))*(6+rnd(12));
     if(merit>rank){target=t;rank=merit;}
   }
   if(target<0 || a.depth[target]-lower(root,target)<8)return false;
   int cap=a.depth[target];++exchangeCounters->holeTrials;++probeStamp;
   traceFront(n,root,target,cap,rimA,frontierA);
   traceFront(n,target,root,cap,rimB,frontierB);
   // Simultaneously solve each donor's connected runs between the two
   // distance fronts. Score at the far end includes all in-run wire delay.
   q.reset();for(int v:frontierA){
     releaseFrom[v]=v;q.push(v,-1,rimA[v].d,lower(v,target));
   }
   vector<int> saving(N),at(N,-1),enter(N,-1);
   int u;
   while((u=q.pop())>=0){
     int m=a.owner[u],du=q.d[u];
     if(rimB[u].tag==probeStamp){
       int gain=cap-du-rimB[u].d;
       if(gain>saving[m]){saving[m]=gain;at[m]=u;enter[m]=releaseFrom[u];}
     }
     for(int v:adj[u]){
       if(v<0 || a.owner[v]!=m || pin[v]>=0 || q.closed[v]==q.epoch)continue;
       int d=du+delay(u,v),h=lower(v,target);
       if(d+h>=cap || (q.stamp[v]==q.epoch && d>=q.d[v]))continue;
       releaseFrom[v]=releaseFrom[u];q.push(v,u,d,h);
     }
   }
   vector<int> candidates;vector<int> merit(N);
   for(int m=0;m<N;m++)if(saving[m]>1){candidates.push_back(m);merit[m]=saving[m]*(7+rnd(10));}
   sort(candidates.begin(),candidates.end(),[&](int i,int j){return merit[i]>merit[j];});
   for(int j=0;j<min(3,(int)candidates.size()) && seconds()<deadline;j++){
     int m=candidates[j];
     relayOwners={n,m};groupIndex[n]=0;groupIndex[m]=1;relayFixed={};
     auto lead=groupRoute(n,{},relayFixed,a.trees[n]->score-1);
     bool win=false;
     if(lead){
       relayFixed[0]=lead;relayNodes=9;
       win=settleRelay(1,a.trees[n]->score-lead->score+exchangeSlack,deadline,fast);
     }
     if(!win && seconds()<deadline){
       // In narrow passages the blocker chooses its alternative first,
       // without consuming either entrance to the released middle track.
       relayFixed={};relayOwners={m,n};groupIndex[m]=0;groupIndex[n]=1;
       int l=enter[m],r=at[m];
       auto alt=groupRoute(m,{l,r,rimA[l].from,rimB[r].from},relayFixed,a.trees[m]->score+saving[m]-1);
       if(alt){relayFixed[0]=alt;relayNodes=7;win=settleRelay(1,a.trees[m]->score-alt->score+exchangeSlack,deadline,fast);}
     }
     for(int owner:relayOwners)groupIndex[owner]=-1;
     if(!win)continue;
     int before=a.score;
     for(int owner:relayOwners){save(owner);a.remove(owner);}
     for(int k=0;k<(int)relayOwners.size();k++)a.put(relayOwners[k],relayFixed[k]);
     ++exchangeCounters->holeFits;exchangeCounters->holeGain+=before-a.score;return true;
   }
   return false;
 }

vector<int> Worker::cycleBlockers(int n){
   auto &probe=shortcuts[n];
   if(probe.original!=a.trees[n] || !rnd(5)){
     probe.original=a.trees[n];probe.cells.clear();
     int root=nets[n].root,target=-1,rank=-1;
     for(int t:nets[n].sink){
       int detour=a.depth[t]-lower(root,t);
       int merit=(detour+3)*(2+rnd(18));
       if(merit>rank){rank=merit;target=t;}
     }
     // Fresh crossing fees favour routes with a few contiguous donors.
     // Some probes use physical delay alone. The final solve always does.
     const int entry=rnd(4)?2+rnd(9):0, step=entry?1:0;
     const int cap=a.depth[target]+8+rnd(12),rot=rnd(6);
     q.reset();
     for(auto [v,p]:a.trees[n]->edges){
       int h=lower(v,target);
       if(v!=target && a.depth[v]+h<=cap)q.push(v,-1,a.depth[v],h);
     }
     for(int u;(u=q.pop())>=0;){
       if(u==target){
         for(int v=u;v>=0;v=q.par[v])probe.cells.push_back(v);
         break;
       }
       for(int i=0;i<6;i++){
         int v=adj[u][(rot+i)%6];
         if(v<0 || q.closed[v]==q.epoch || (pin[v]>=0 && pin[v]!=n))continue;
         int owner=a.owner[v],fee=owner<0 || owner==n?0:(owner==a.owner[u]?step:entry);
         int g=q.d[u]+delay(u,v)+fee,h=lower(v,target);
         if(g+h<=cap)q.push(v,u,g,h);
       }
     }
   }
   vector<pair<int,int>> hits;
   for(int v:probe.cells){
     int m=a.owner[v];if(m<0 || m==n)continue;
     auto it=find_if(hits.begin(),hits.end(),[&](auto h){return h.second==m;});
     if(it==hits.end())hits.emplace_back(1,m);else ++it->first;
   }
   for(auto &h:hits)h.first=(2+h.first)*(6+rnd(9));
   sort(hits.rbegin(),hits.rend());
   vector<int> out;for(auto h:hits)out.push_back(h.second);
   return out;
 }

bool Worker::cycleRoute(int start,double deadline){
   if(seconds()>=deadline || !modified.empty())return false;
   ++exchangeCounters->cycleCalls;
   // Probe at most three outgoing arcs at each level; prefer k=3 or k=4
   // independently on each call. Keep the graph local to this transaction.
   vector<vector<int>> arcs(N);vector<bool> seen(N);
   auto neighbors=[&](int n)->const vector<int>&{
     if(!seen[n]){arcs[n]=cycleBlockers(n);seen[n]=true;}
     return arcs[n];
   };
   vector<int> ids{start};
   auto follow=[&](auto &&self,int length)->bool{
     if(seconds()>=deadline)return false;
     const auto &next=neighbors(ids.back());
     if(int(ids.size())==length)return find(next.begin(),next.end(),start)!=next.end();
     for(int i=0;i<min(3,int(next.size()));i++){
       int m=next[i];if(find(ids.begin(),ids.end(),m)!=ids.end())continue;
       ids.push_back(m);if(self(self,length))return true;ids.pop_back();
     }
     return false;
   };
   int k=rnd(3)?3:4;
   if(!follow(follow,k)){k=7-k;if(!follow(follow,k))return false;}
   ++exchangeCounters->cycleFound[k];
   vector<int> extras;
   int total=0;
   for(int i=0;i<k;i++){
     groupIndex[ids[i]]=i;total+=a.trees[ids[i]]->score;
     for(int m:arcs[ids[i]])if(find(ids.begin(),ids.end(),m)==ids.end())extras.push_back(m);
   }
   struct Reset{
     vector<int>&index;const vector<int>&ids;
     ~Reset(){for(int m:ids)index[m]=-1;}
   }reset{groupIndex,ids};
   vector<int> order(k);iota(order.begin(),order.end(),0);
   int best=total+exchangeSlack+1,bestK=0;
   GroupRoutes winner{};int displaced=-1;
   for(int trial=0;trial<cycleOrders && seconds()<deadline;trial++){
     if(trial==1)reverse(order.begin(),order.end());
     if(trial>=2)shuffle(order.begin(),order.end(),rng);
     int extra=trial>=2 && !extras.empty() && !rnd(3)?extras[rnd(extras.size())]:-1;
     if(extra>=0)groupIndex[extra]=k;
     GroupRoutes fixed{};
     int sum=0,remaining=0;
     for(int m:ids)for(int t:nets[m].sink)remaining+=lower(nets[m].root,t);
     bool legal=true;
     for(int i:order){
       int n=ids[i];for(int t:nets[n].sink)remaining-=lower(nets[n].root,t);
       auto tree=groupRoute(n,{},fixed,best-1-sum-remaining);
       if(!tree){legal=false;break;}
       sum+=tree->score;fixed[i]=tree;
     }
     if(extra>=0)groupIndex[extra]=-1;
     if(!legal || sum>=best)continue;
     // Determine the largest *actual* cycle of old cells traded by the
     // proposal. A graph cycle can also yield a cheaper open transfer.
     bool edge[4][4]{};int contacts=0;
     for(int i=0;i<k;i++)for(auto [v,p]:fixed[i]->edges){
       int m=a.owner[v];if(m<0 || m==ids[i])continue;
       if(m==extra){if(!a.interior(v))legal=false;++contacts;}
       else if(groupIndex[m]>=0)edge[i][groupIndex[m]]=true;
     }
     if(!legal || contacts>6)continue;
     int closed=0;
     for(int i=0;i<k;i++)for(int j=0;j<k;j++)if(edge[i][j])
       for(int h=0;h<k;h++)if(h!=i && edge[j][h]){
         if(edge[h][i])closed=max(closed,3);
         for(int l=0;l<k;l++)if(l!=i && l!=j && edge[h][l] && edge[l][i])closed=4;
       }
     best=sum;winner=fixed;bestK=closed;displaced=contacts?extra:-1;
   }
   if(!winner[0])return false;
   const int before=a.score;
   for(int n:ids){save(n);a.remove(n);}
   if(displaced>=0){
     ++lseq;
     for(int i=0;i<k;i++)for(auto [v,p]:winner[i]->edges)locked[v]=lseq;
     for(int i=0;i<k;i++)for(auto [v,p]:winner[i]->edges){
       int owner=a.owner[v];
       if(owner>=0 && !displace(v,owner,1)){rollback();return false;}
     }
   }
   for(int i=0;i<k;i++)a.put(ids[i],winner[i]);
   if(a.score>before+exchangeSlack){rollback();return false;}
   ++exchangeCounters->cycleWins[k];exchangeCounters->cycleGain[k]+=before-a.score;
   ++exchangeCounters->cycleReal[bestK];exchangeCounters->cycleRealGain[bestK]+=before-a.score;
   if(displaced>=0)++exchangeCounters->cycleShoved;
   return true;
 }

const Move moves::cycle{[](Worker& w, const MoveTarget& t) {
    return w.cycleRoute(t.net, t.deadline);
}};

const Move moves::fastExchange{[](Worker& w, const MoveTarget& t) {
    return w.exchangeTrack(t.net, t.deadline, true);
}};

const Move moves::exchange{[](Worker& w, const MoveTarget& t) {
    return w.exchangeTrack(t.net, t.deadline);
}};

} // namespace routing
