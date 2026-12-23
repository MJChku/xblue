// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/search/walk_mask.hpp"
#include "routing/refine/vacancy_repair.hpp"
#include "routing/refine/move.hpp"
#include "routing/config/config.hpp"
#include "routing/construct/planning.hpp"
#include "routing/core/geometry.hpp"
#include "routing/parallel/leases.hpp"
#include "routing/parallel/worker.hpp"
#include "routing/schedule/clock.hpp"
#include "routing/search/wave.hpp"

namespace routing {

 // A small crossing toll is used only to identify an aspirational path and
 // its owners. All low-level and high-level CBS costs are physical delay.
 // Enumerate one- and two-vertex gaps between free paths from both ends.
 // Each candidate group has a specific strictly shorter connection it can open.
vector<int> Worker::frontierGroup(int n){
   const auto &net=nets[n];
   int target=net.sink[rnd(net.sink.size())];
   for(int t:net.sink)if(a.depth[t]-lower(net.root,t)>a.depth[target]-lower(net.root,target) && rnd(3))target=t;
   int cap=a.depth[target],rot=rnd(6);
   if(cap<=lower(net.root,target))return {};
   vector<int> frontier;
   for(int side=0;side<2;side++){
     int from=side?target:net.root,to=side?net.root:target;
     auto &f=approach[side];++f.epoch;
     q.reset();q.push(from,-1,0,lower(from,to));
     for(int u;(u=q.pop())>=0;){
       for(int j=0;j<6;j++){
         int v=rotatedSteps[u][j+rot].to;
         if(v<0 || q.closed[v]==q.epoch || (pin[v]>=0 && pin[v]!=n))continue;
         int d=q.d[u]+delay(u,v),h=lower(v,to);
         if(d+h>=cap)continue;
         if(a.owner[v]<0 || a.owner[v]==n){q.push(v,u,d,h);continue;}
         if(f.stamp[v]!=f.epoch){
           f.stamp[v]=f.epoch;f.nearby[v]=d;if(!side)frontier.push_back(v);
         }else f.nearby[v]=min(f.nearby[v],d);
       }
     }
   }
   vector<int> ids;
   auto &f=approach[0],&b=approach[1];
   double best=0;
   auto candidate=[&](int u,int v,int d){
     if(b.stamp[v]!=b.epoch)return;
     int gain=cap-d-b.nearby[v];
     if(gain<=0)return;
     double value=(gain+1)*(0.25+(rng()%1000)*.001)/(3.+min(12,a.load[u])+min(12,a.load[v]));
     if(value<=best)return;
     best=value;ids={n,a.owner[u]};if(a.owner[v]!=a.owner[u])ids.push_back(a.owner[v]);
   };
   for(int v:frontier){
     candidate(v,v,f.nearby[v]);
     for(int w:adj[v])if(w>=0)candidate(v,w,f.nearby[v]+delay(v,w));
   }
   return ids;
 }

vector<int> Worker::selectGroup(int n){
   const auto &net=nets[n];
   int target=net.sink[rnd(net.sink.size())];
   for(int t:net.sink)if(a.depth[t]-lower(net.root,t)>a.depth[target]-lower(net.root,target) && rnd(4))target=t;
   int cap=a.depth[target];
   if(cap<=lower(net.root,target))return {};
   int toll=2+rnd(19),rotation=rnd(6);
   q.reset();q.push(net.root,-1,0,lower(net.root,target));
   for(int u;(u=q.pop())>=0;){
     if(u==target)break;
     for(int j=0;j<6;j++){
       int v=rotatedSteps[u][j+rotation].to;
       if(v<0 || q.closed[v]==q.epoch || (pin[v]>=0 && pin[v]!=n))continue;
       int owner=a.owner[v];
       int g=q.d[u]+delay(u,v)+(owner>=0 && owner!=n?toll:0),h=lower(v,target);
       if(g+h<cap)q.push(v,u,g,h);
     }
   }
   if(q.closed[target]!=q.epoch)return {};
   vector<pair<int,int>> hits;
   for(int v=target;v>=0;v=q.par[v]){
     int owner=a.owner[v];
     if(owner<0 || owner==n)continue;
     auto it=find_if(hits.begin(),hits.end(),[&](auto e){return e.second==owner;});
     if(it==hits.end())hits.emplace_back(1,owner);
     else ++it->first;
   }
   if(hits.empty())return {};
   shuffle(hits.begin(),hits.end(),rng);
   stable_sort(hits.begin(),hits.end(),greater<pair<int,int>>());
   vector<int> ids{n};
   for(auto [count,m]:hits){
     ids.push_back(m);
     if(ids.size()==5)break;
   }
   return ids;
 }

bool Worker::stillBlocked(int n,int cap)const{
   for(auto &f:failures[n]){
     if(f.cap<cap || f.cap<0)continue;
     bool valid=true;
     for(auto [first,bits]:f.blocked){
       while(bits){
         int v=first+__builtin_ctz(bits),m=a.owner[v];bits&=bits-1;
         if(groupBan[v]!=banStamp && (m<0 || groupIndex[m]>=0)){valid=false;break;}
       }
       if(!valid)break;
     }
     if(valid)return true;
   }
   return false;
 }

void Worker::rememberFailure(int n,int cap){
   auto& envelope=waveGrid.failureEnvelopes[n];
   // Both the delay bounds and pin exclusions are session constants. Only
   // occupancy and temporary bans are private to this particular search.
   call_once(envelope.initialized,[&]{envelope.build(n,waveGrid.index);});
   auto &f=failures[n][nextFailure[n]];nextFailure[n]^=1;f.cap=cap;f.blocked.clear();
   for(const auto& block:envelope.blocks)if(block.minimum<=cap){
     uint32_t blocked=wave.groupMask.window(block.first);
     if(!blocked)continue;
     uint32_t eligible=0;int j=0,count=block.end-block.first;
#ifdef __AVX2__
     auto ceiling=_mm256_set1_epi32(cap+1);
     for(;j+8<=count;j+=8){
       auto values=_mm256_loadu_si256(reinterpret_cast<const __m256i*>(envelope.cost.data()+block.first+j));
       unsigned mask=_mm256_movemask_ps(_mm256_castsi256_ps(_mm256_cmpgt_epi32(ceiling,values)));
       eligible|=mask<<j;
     }
#endif
     for(;j<count;++j)if(envelope.cost[block.first+j]<=cap)eligible|=uint32_t(1)<<j;
     if(eligible&blocked)f.blocked.emplace_back(block.first,eligible&blocked);
   }
 }

Ptr Worker::groupRoute(int n,const vector<int> &bans,const GroupRoutes &obstacles,int cap,Ptr previous){
   MaskScope mask(*this,n,nullptr,bans,obstacles);
   ++banStamp;
   for(int v:bans)groupBan[v]=banStamp;
   for(auto &t:obstacles)if(t)for(auto [v,p]:t->edges)groupBan[v]=banStamp;
   if(useVacancyRepair && cap>=0 && cap<200000 && !previous && !repairGrid.index.empty() &&
      (!bans.empty() || any_of(obstacles.begin(),obstacles.end(),[](const Ptr& t){return bool(t);})))
     return repairAffected(*this,n,cap);
   int root=nets[n].root;
   if(groupBan[root]==banStamp)return {};
   // Each tree vertex seeds A* with its exact root distance. Including the
   // root keeps each new sink globally shortest under this node's constraints.
   ++treeStamp;
   auto tree=make_shared<Tree>();tree->edges.emplace_back(root,-1);
   groupTree[root]=treeStamp;groupDepth[root]=0;
   // A prefix of a formerly optimal path stays optimal after adding bans
   // if all its vertices survive. Only disconnected sinks need new searches.
   if(previous)for(auto [v,p]:previous->edges){
     if(p<0 || groupTree[p]!=treeStamp || groupBan[v]==banStamp)continue;
     tree->edges.emplace_back(v,p);
     tree->space+=spaceCost(p,v);
     groupTree[v]=treeStamp;groupDepth[v]=groupDepth[p]+delay(p,v);
   }
   vector<int> targets=nets[n].sink;shuffle(targets.begin(),targets.end(),rng);
   int remaining=0;
   for(int t:targets)remaining+=lower(root,t);
   int rot=rnd(6);
   bool packed=true && !waveGrid.index.empty() && cap>=0 && cap<200000;
   bool bounded=config.BOUNDEDWAVE && !repairGrid.index.empty() && cap>=0 && cap<200000;
   bool prepared=false;
   const bool canCache=packed && !previous && size_t(N)*V<=6000000;
   if(canCache && stillBlocked(n,cap))return {};
   for(int t:targets){
     remaining-=lower(root,t);
     int ceiling=cap-remaining-tree->score;
     if(groupBan[t]==banStamp || ceiling<lower(root,t))return {};
     if(groupTree[t]!=treeStamp){
       if(packed){
       if(!prepared){wave.prepare<false>(a,n,groupIndex,groupBan,banStamp,0);
         wave.groupMask.prepare(a,n,groupIndex,bans,obstacles);prepared=true;}
       if(!wave.path<false>(tree->edges,groupDepth,t,ceiling,rot,0,0)){if(canCache)rememberFailure(n,cap);return {};}
       }else if(bounded){
         if(!boundedPath(n,tree->edges,t,ceiling,rot))return {};
       }else{
       q.reset();
       for(auto [v,p]:tree->edges){
         int h=lower(v,t);
         if(groupDepth[v]+h<=ceiling)q.push(v,-1,groupDepth[v],h);
       }
       for(int u;(u=q.pop())>=0;){
         if(u==t)break;
         for(int j=0;j<6;j++){
           int v=rotatedSteps[u][j+rot].to;
           if(v<0 || q.closed[v]==q.epoch || groupBan[v]==banStamp ||
              (pin[v]>=0 && pin[v]!=n) || (a.owner[v]>=0 && groupIndex[a.owner[v]]<0))continue;
           int g=q.d[u]+delay(u,v),h=lower(v,t);
           if(g+h<=ceiling)q.push(v,u,g,h);
         }
       }
       if(q.closed[t]!=q.epoch)return {};
       }
       size_t begin=tree->edges.size();
       for(int v=t;groupTree[v]!=treeStamp;){
         int p,depth;
         if(packed){
           int pos=waveGrid.index[v];p=waveGrid.original[wave.parent[pos]];
           depth=v==t?wave.dist[pos]:~wave.dist[pos];
         }else if(bounded){
           const auto& cell=boundedCells[repairGrid.index[v]];
           p=repairGrid.original[cell.parent];depth=~cell.cost;
         }else{p=q.par[v];depth=q.d[v];}
         groupTree[v]=treeStamp;groupDepth[v]=depth;
         tree->edges.emplace_back(v,p);tree->space+=spaceCost(v,p);v=p;
       }
       reverse(tree->edges.begin()+begin,tree->edges.end());
     }
     tree->score+=groupDepth[t];
     if(tree->score+remaining>cap)return {};
   }
   if(previous){
     ++lseq;
     for(int t:targets)locked[t]=lseq;
     for(auto it=tree->edges.rbegin();it!=tree->edges.rend();it++){
       auto [v,p]=*it;
       if(p>=0 && locked[v]==lseq)locked[p]=lseq;
     }
     tree->edges.erase(remove_if(tree->edges.begin(),tree->edges.end(),[&](auto edge){
       auto [v,p]=edge;if(locked[v]==lseq)return false;
       tree->space-=spaceCost(v,p);return true;
     }),tree->edges.end());
   }
   // Keep an already optimal incumbent when feasible. It fits its
   // neighbors, and reduces gratuitous conflicts along untouched branches.
   auto old=a.trees[n];
   if(old->score==tree->score && rnd(5)){
     bool fits=true;
     for(auto [v,p]:old->edges)if(groupBan[v]==banStamp){fits=false;break;}
     if(fits)return old;
   }
   return tree;
 }

void Worker::inspectGroup(GroupNode &node,int size){
   ++conflictEpoch;node.conflicts=0;node.first=-1;
   for(int i=0;i<size;i++)for(auto [v,p]:node.routes[i]->edges){
     if(conflictStamp[v]==conflictEpoch){
       if(!node.conflicts){node.first=v;node.left=conflictOwner[v];node.right=i;}
       ++node.conflicts;
     }else{conflictStamp[v]=conflictEpoch;conflictOwner[v]=i;}
   }
 }

Ptr Worker::corridorPlan(int n){
   ++tubeEpoch;
   vector<int> cells;
   auto add=[&](int v){if(tube[v]!=tubeEpoch){tube[v]=tubeEpoch;cells.push_back(v);}};
   auto include=[&](Ptr t){for(auto [v,p]:t->edges)add(v);};
   include(a.trees[n]);
   if(!archive[n].empty())include(archive[n][rnd(archive[n].size())]);
   if(!recent[n].empty())include(recent[n][rnd(recent[n].size())]);
   for(int j=0,passes=rnd(3);j<passes;j++){
     int count=cells.size();for(int i=0;i<count;i++)for(int v:adj[cells[i]])if(v>=0)add(v);
   }
   auto proposal=make_shared<Tree>();
   int root=nets[n].root,remaining=nets[n].sink.size(),rot=rnd(6),crossing=2+rnd(15);
   q.reset();q.push(root,-1,0,0);
   for(int u;(u=q.pop())>=0;){
     if(terminal[u]==n && !--remaining)break;
     for(int j=0;j<6;j++){
       int v=rotatedSteps[u][j+rot].to;if(v<0 || tube[v]!=tubeEpoch || q.closed[v]==q.epoch ||
          (pin[v]>=0 && pin[v]!=n))continue;
       int m=a.owner[v],pen=0;
       if(m>=0 && m!=n)pen=m==a.owner[u]?1:crossing;
       q.push(v,u,q.d[u]+delay(u,v)*2+pen,0);
     }
   }
   if(remaining)return {};
   ++treeStamp;groupTree[root]=treeStamp;groupDepth[root]=0;proposal->edges.emplace_back(root,-1);
   for(int t:nets[n].sink){
     size_t start=proposal->edges.size();
     for(int u=t;groupTree[u]!=treeStamp;u=q.par[u]){
       groupTree[u]=treeStamp;proposal->edges.emplace_back(u,q.par[u]);
     }
     reverse(proposal->edges.begin()+start,proposal->edges.end());
     for(size_t j=start;j<proposal->edges.size();j++){
       auto [v,p]=proposal->edges[j];groupDepth[v]=groupDepth[p]+delay(v,p);
       proposal->space+=spaceCost(p,v);
     }
     proposal->score+=groupDepth[t];
   }
   return proposal->score<a.trees[n]->score?proposal:Ptr{};
 }

bool Worker::catalogGroup(int n,double deadline){
   auto plan=corridorPlan(n);if(!plan)return false;
   vector<int> owners{n};
   for(auto [v,p]:plan->edges){
     int m=a.owner[v];
     if(m<0 || find(owners.begin(),owners.end(),m)!=owners.end())continue;
     owners.push_back(m);
   }
   if(owners.size()==1){save(n);a.remove(n);a.put(n,plan);return true;}
   if(owners.size()>5){
     shuffle(owners.begin()+1,owners.end(),rng);owners.resize(5);
     return solveGroup(owners,deadline);
   }
   return solveGroup(owners,deadline,plan);
 }

vector<int> Worker::ownerGroup(int n){
   int root=nets[n].root,t=nets[n].sink[rnd(nets[n].sink.size())],high=0;
   bool internal=rnd(3)==0;
   for(auto [v,p]:a.trees[n]->edges){
     if((terminal[v]!=n && (!internal || a.child[v]<2)) || p<0)continue;
     int value=(a.depth[v]-lower(root,v))*max(1,a.load[v])*(8+rnd(24));
     if(value>high){high=value;t=v;}
   }
   int cap=a.depth[t],fee=1+rnd(11);
   if(cap<=lower(root,t))return {};
   ++altEpoch;states.clear();ownerQueue.resize(cap+1);
   for(auto &q:ownerQueue)q.clear();
   int pos=cap,limit=config.OWNERNODES,rot=rnd(6);
   auto insert=[&](OwnerState s){
     int v=s.v,key=s.g+lower(v,t)+fee*s.count;
     if(key>=cap)return;
     if(altStamp[v]!=altEpoch){altStamp[v]=altEpoch;alternatives[v].fill(-1);}
     auto &slots=alternatives[v];
     int place=-1,worst=-1,largest=-1;
     for(int i=0;i<4;i++){
       if(slots[i]<0){place=i;continue;}
       auto &old=states[slots[i]];
       if(old.g<=s.g && old.count<=s.count){
         bool subset=true;for(int j=0;j<old.count;j++)if(!s.contains(old.owners[j])){subset=false;break;}
         if(subset)return;
       }
       if(s.g<=old.g && s.count<=old.count){
         bool subset=true;for(int j=0;j<s.count;j++)if(!old.contains(s.owners[j])){subset=false;break;}
         if(subset){old.live=false;slots[i]=-1;place=i;continue;}
       }
       int rank=old.g+fee*old.count;
       if(rank>largest){largest=rank;worst=i;}
     }
     if(place<0){
       if(s.g+fee*s.count>=largest)return;
       place=worst;states[slots[place]].live=false;
     }
     slots[place]=states.size();ownerQueue[key].push_back(states.size());states.push_back(s);pos=min(pos,key);
   };
   for(auto [v,p]:a.trees[n]->edges){OwnerState s;s.v=v;s.g=a.depth[v];insert(s);}
   vector<int> best;
   int bestValue=0,goals=0;
   for(int pops=0;pops<limit && pos<cap;){
     if(ownerQueue[pos].empty()){++pos;continue;}
     int index=ownerQueue[pos].back();ownerQueue[pos].pop_back();
     OwnerState s=states[index];if(!s.live)continue;++pops;
     if(s.v==t){
       if(!s.count)continue;
       int score=(cap-s.g)*(5+rnd(5))/(2+s.count);
       if(score>bestValue){bestValue=score;best={n};best.insert(best.end(),s.owners.begin(),s.owners.begin()+s.count);}
       if(++goals==3)break;
       continue;
     }
     for(int j=0;j<6;j++){
       int v=adj[s.v][(j+rot)%6];
       if(v<0 || (pin[v]>=0 && pin[v]!=n))continue;
       OwnerState child=s;child.v=v;child.g+=delay(s.v,v);
       if(child.g+lower(v,t)+fee*child.count>=cap)continue;
       int m=a.owner[v];
       if(m>=0 && m!=n && !child.contains(m)){
         if(child.count==4)continue;
         child.owners[child.count++]=m;
       }
       insert(child);
     }
   }
   return best;
 }

void Worker::traceFront(int n,int start,int target,int cap,vector<Approach>&rim,vector<int>&front){
   front.clear();q.reset();q.push(start,-1,0,lower(start,target));
   int rot=rnd(6);
   for(int u;(u=q.pop())>=0;){
     int du=q.d[u];
     for(int j=0;j<6;j++){
       int v=rotatedSteps[u][j+rot].to;
       if(v<0 || (pin[v]>=0 && pin[v]!=n))continue;
       int d=du+delay(u,v),h=lower(v,target);
       if(d+h>=cap)continue;
       if(a.owner[v]>=0 && a.owner[v]!=n){
         auto &e=rim[v];
         if(e.tag!=probeStamp){front.push_back(v);e={probeStamp,d,u};}
         else if(d<e.d)e={probeStamp,d,u};
       }else if(q.closed[v]!=q.epoch)q.push(v,u,d,h);
     }
   }
 }

 // Route a displaced owner with a small, fresh toll for entering another
 // occupied track. A long run beside a single tree nominates one additional
 // owner. Pins and the agreed replacement trees are always hard obstacles.
Ptr Worker::relayTree(int n,GroupRoutes const& fixed,int cap,int toll,bool fast){
   ++banStamp;
   for(auto &route:fixed)if(route)for(auto [v,p]:route->edges)groupBan[v]=banStamp;
   int root=nets[n].root;
   if(groupBan[root]==banStamp)return {};
   ++treeStamp;groupTree[root]=treeStamp;groupDepth[root]=0;
   auto tree=make_shared<Tree>();tree->edges.emplace_back(root,-1);
   auto targets=nets[n].sink;shuffle(targets.begin(),targets.end(),rng);
   int rot=rnd(6);
   bool packed=true && !waveGrid.index.empty() && cap>=0 && cap<200000;
   bool exact=fast && !repairGrid.index.empty() && cap>=0 && cap<200000;
   bool prepared=false;int remaining=0;if(packed)for(int t:targets)remaining+=lower(root,t);
   for(int t:targets){
     int limit=cap-tree->score; if(packed){remaining-=lower(root,t);limit-=remaining;if(lower(root,t)>limit)return {};}
     if(groupBan[t]==banStamp)return {};
     if(groupTree[t]!=treeStamp){
       if(packed){
       if(!prepared){wave.prepare<true>(a,n,groupIndex,groupBan,banStamp,toll);prepared=true;}
       if(!wave.path<true>(tree->edges,groupDepth,t,cap+80,rot,toll,limit))return {};
       }else if(exact){
         if(!prepared){repairWave.prepare(repairGrid,a,n,groupIndex,groupBan,banStamp,toll);prepared=true;}
         if(!repairWave.path(repairGrid,tree->edges,groupDepth,t,cap+80,rot,toll))return {};
       }else{
       q.reset();
       for(auto [v,p]:tree->edges)q.push(v,-1,groupDepth[v],lower(v,t));
       int u;
       while((u=q.pop())>=0 && u!=t){
         if(q.lo>cap+80)return {};
         for(int j=0;j<6;j++){
           int v=rotatedSteps[u][j+rot].to;if(v<0 || q.closed[v]==q.epoch ||
               groupTree[v]==treeStamp || groupBan[v]==banStamp || (pin[v]>=0 && pin[v]!=n))continue;
           int m=a.owner[v],fee=0;
           if(m>=0 && groupIndex[m]<0)fee=(a.owner[u]==m?1:toll)+min(8,a.load[v]);
           q.push(v,u,q.d[u]+delay(u,v)+fee,lower(v,t));
         }
       }
       if(u<0)return {};
       }
       size_t begin=tree->edges.size();
       for(int v=t;groupTree[v]!=treeStamp;){
         int p=exact?repairGrid.original[repairWave.parent[repairGrid.index[v]]]:
               packed?waveGrid.original[wave.parent[waveGrid.index[v]]]:q.par[v];
         tree->edges.emplace_back(v,p);v=p;
       }
       reverse(tree->edges.begin()+begin,tree->edges.end());
       for(size_t k=begin;k<tree->edges.size();k++){
         auto [v,p]=tree->edges[k];groupTree[v]=treeStamp;
         groupDepth[v]=groupDepth[p]+delay(v,p);tree->space+=spaceCost(p,v);
       }
     }
     tree->score+=groupDepth[t];if(tree->score>cap)return {};
   }
   return tree;
 }

bool Worker::settleRelay(int idx,int credit,double deadline,bool fast){
   if(idx==(int)relayOwners.size())return credit>0;
   if(seconds()>=deadline || relayNodes<=0)return false;
   int n=relayOwners[idx],old=a.trees[n]->score;
   for(int trial=0;trial<3 && relayNodes>0;trial++){
     if(trial && (relayOwners.size()>=5 || seconds()>=deadline))break;
     --relayNodes;
     int allowance=credit+(idx+1<(int)relayOwners.size()?30:0);
     Ptr tree=trial?relayTree(n,relayFixed,old+allowance+20,trial==1?18:8,fast):
                     groupRoute(n,{},relayFixed,old+allowance-1);
     if(!tree)continue;
     auto oldSize=relayOwners.size();
     for(auto [v,p]:tree->edges){
       int m=a.owner[v];if(m>=0 && groupIndex[m]<0){
         groupIndex[m]=relayOwners.size();relayOwners.push_back(m);
       }
     }
     if(relayOwners.size()<=5){
       relayFixed[idx]=tree;
       if(settleRelay(idx+1,credit+old-tree->score,deadline,fast))return true;
       relayFixed[idx].reset();
     }
     while(relayOwners.size()>oldSize){groupIndex[relayOwners.back()]=-1;relayOwners.pop_back();}
   }
   return false;
 }

bool Worker::groupSearch(int n,double deadline){
   if(rnd(100)<config.OWNERPATH)return solveGroup(ownerGroup(n),deadline);
   if(rnd(100)<config.CATALOG)return catalogGroup(n,deadline);
   vector<int> ids=rnd(100)<config.FRONTIER?frontierGroup(n):selectGroup(n);
   return solveGroup(ids,deadline);
 }

bool Worker::interleave(const vector<int> &ids,const GroupNode &base,int cap,GroupNode &result){
   struct Job {int i,t,bound,rank;};
   vector<Job> jobs;int left=base.sum,total=0,rot=rnd(6);
   array<shared_ptr<Tree>,5> partial{};
   ++partialEpoch;
   int size=ids.size(),kind=rnd(3);
   for(int i=0;i<size;i++){
     int n=ids[i],root=nets[n].root;
     partial[i]=make_shared<Tree>();partial[i]->edges.emplace_back(root,-1);
     for(auto [v,p]:base.routes[i]->edges){
       groupDepth[v]=p<0?0:groupDepth[p]+delay(p,v);
       if(terminal[v]==n){
         int gain=a.depth[v]-groupDepth[v],tie=rnd(256);
         int rank=kind==0?gain*32+tie:kind==1?groupDepth[v]+tie:tie;
         jobs.push_back({i,v,groupDepth[v],rank});
       }
     }
     partialStamp[root]=partialEpoch;partialOwner[root]=i;partialDepth[root]=0;
   }
   sort(jobs.begin(),jobs.end(),[](auto a,auto b){return a.rank>b.rank;});
   for(auto job:jobs){
     int i=job.i,n=ids[i],t=job.t;left-=job.bound;
     int ceiling=cap-total-left;
     if(partialStamp[t]!=partialEpoch){
       ++banStamp;for(int v:base.bans[i])groupBan[v]=banStamp;
       q.reset();
       for(auto [v,p]:partial[i]->edges){
         int h=lower(v,t);if(partialDepth[v]+h<=ceiling)q.push(v,-1,partialDepth[v],h);
       }
       int u;
       while((u=q.pop())>=0 && u!=t){
         for(int j=0;j<6;j++){
           int v=rotatedSteps[u][j+rot].to;
           if(v<0 || q.closed[v]==q.epoch || groupBan[v]==banStamp ||
              (pin[v]>=0 && pin[v]!=n) || (a.owner[v]>=0 && groupIndex[a.owner[v]]<0) ||
              (partialStamp[v]==partialEpoch && partialOwner[v]!=i))continue;
           int g=q.d[u]+delay(u,v),h=lower(v,t);
           if(g+h<=ceiling)q.push(v,u,g,h);
         }
       }
       if(u<0)return false;
       size_t begin=partial[i]->edges.size();
       for(int v=t;partialStamp[v]!=partialEpoch;v=q.par[v]){
         int p=q.par[v];partialStamp[v]=partialEpoch;partialOwner[v]=i;partialDepth[v]=q.d[v];
         partial[i]->edges.emplace_back(v,p);partial[i]->space+=spaceCost(p,v);
       }
       reverse(partial[i]->edges.begin()+begin,partial[i]->edges.end());
     }
     if(partialOwner[t]!=i || partialDepth[t]>ceiling)return false;
     total+=partialDepth[t];partial[i]->score+=partialDepth[t];
   }
   result=base;result.sum=total;result.conflicts=0;
   for(int i=0;i<size;i++)result.routes[i]=partial[i];
   return true;
 }

bool Worker::localChange(int n,const Ptr &trial){
   const auto &old=a.trees[n];
   if(old==trial)return true;
   ++treeStamp;
   int xmin=W,xmax=-1,ymin=H,ymax=-1,kept=0;
   auto mark=[&](int v){
     xmin=min(xmin,px[v]);xmax=max(xmax,px[v]);
     ymin=min(ymin,py[v]);ymax=max(ymax,py[v]);
   };
   for(auto [v,p]:trial->edges){
     if(p<0)continue;
     if(a.owner[v]==n && a.parent[v]==p){groupTree[v]=treeStamp;++kept;}
     else{mark(v);mark(p);}
   }
   for(auto [v,p]:old->edges)if(p>=0 && groupTree[v]!=treeStamp){mark(v);mark(p);}
   return kept>0 && 2*kept>=int(old->edges.size())-1 && xmax-xmin<=18 && ymax-ymin<=18;
 }

bool Worker::solveGroup(const vector<int> &ids,double deadline,Ptr proposal){
   if(ids.size()<2 || seconds()>=deadline)return false;
   GroupLease lease(omp_get_thread_num());
   for(int m:ids)if(!lease.include(a.trees[m]->edges))return false;
   if(proposal && !lease.include(proposal->edges))return false;
   ++groupCounters->groupTrials;
   int size=ids.size(),incumbent=0;
   for(int i=0;i<size;i++){groupIndex[ids[i]]=i;incumbent+=a.trees[ids[i]]->score;}
   struct Reset {vector<int>&index;const vector<int>&ids;~Reset(){for(int n:ids)index[n]=-1;}} reset{groupIndex,ids};
   GroupNode initial;
   GroupRoutes empty{},winner{};
   int best=incumbent;
   for(int i=0;i<size;i++){
     auto tree=groupRoute(ids[i],{},empty,a.trees[ids[i]]->score);
     if(!tree || !lease.include(tree->edges))return false;
     initial.routes[i]=tree;initial.sum+=tree->score;
   }
   if(initial.sum>=best)return false;
   Menu menu(size,*this);
   for(int i=0;i<size;i++){
     menu.add(i,a.trees[ids[i]]);menu.add(i,initial.routes[i]);
   }
   if(proposal)menu.add(0,proposal);
   inspectGroup(initial,size);
   int lowerBound=initial.sum;
   auto accept=[&](const GroupNode &node){
     if(node.sum<best && !node.conflicts){winner=node.routes;best=node.sum;return true;}
     return false;
   };
   auto later=[](const GroupNode &a,const GroupNode &b){
     return a.sum!=b.sum?a.sum>b.sum:a.conflicts>b.conflicts;
   };
   priority_queue<GroupNode,vector<GroupNode>,decltype(later)> open(later);
   if(!accept(initial))open.push(initial);
   int budget=config.GROUPNODES;
   for(int visit=0;visit<budget && !open.empty() && seconds()<deadline;visit++){
     GroupNode node=open.top();open.pop();
     if(node.sum>=best)break;
     ++groupCounters->groupNodes;
     // Construct a feasible upper bound by granting one candidate priority.
     // Remaining members take exact trees with earlier routes fixed.
     if(visit==0 || visit==3){
       GroupNode upper=node;
       if(proposal && !visit){upper.sum+=proposal->score-upper.routes[0]->score;upper.routes[0]=proposal;}
       GroupRoutes fixed{};
       vector<int> order(size);iota(order.begin(),order.end(),0);
       if(visit)shuffle(order.begin(),order.end(),rng);
       bool valid=true;
       for(int i:order){
         bool clash=false;
         for(auto [v,p]:upper.routes[i]->edges)if(conflictStamp[v]==-1){clash=true;break;}
         if(clash){
           Ptr tree=groupRoute(ids[i],node.bans[i],fixed,best-1-upper.sum+upper.routes[i]->score,upper.routes[i]);
           if(!tree || !lease.include(tree->edges)){valid=false;break;}
           upper.sum+=tree->score-upper.routes[i]->score;upper.routes[i]=tree;menu.add(i,tree);
         }
         fixed[i]=upper.routes[i];
         for(auto [v,p]:fixed[i]->edges)conflictStamp[v]=-1;
       }
       for(auto &tree:fixed)if(tree)for(auto [v,p]:tree->edges)conflictStamp[v]=0;
       if(valid){upper.conflicts=0;if(accept(upper))++groupCounters->groupSequential;}
     }
     if(node.sum<best && (visit==1 || visit==4)){
       GroupNode routed;
       if(interleave(ids,node,best-1,routed)){
         bool reserved=true;
         for(int i=0;i<size;i++)if(!lease.include(routed.routes[i]->edges)){reserved=false;break;}
         if(reserved){
           for(int i=0;i<size;i++)menu.add(i,routed.routes[i]);
           accept(routed);
         }
       }
     }
     if(node.sum>=best)continue;
     for(int i:{node.left,node.right}){
       GroupNode child=node;
       child.bans[i].push_back(node.first);
       auto tree=groupRoute(ids[i],child.bans[i],empty,best-1-node.sum+node.routes[i]->score,node.routes[i]);
       if(!tree || !lease.include(tree->edges))continue;
       child.sum+=tree->score-child.routes[i]->score;child.routes[i]=tree;menu.add(i,tree);
       inspectGroup(child,size);
       if(accept(child)){++groupCounters->groupSplits;continue;}
       if(child.sum<best)open.push(move(child));
     }
   }
   GroupRoutes partial{};
   if(best>initial.sum)menu.combine(0,0,{},partial,best,winner);
   if(best==incumbent)return false;
   for(int i=1;i<size;i++)if(!localChange(ids[i],winner[i]))return false;
   for(int i=0;i<size;i++)if(winner[i]!=a.trees[ids[i]]){save(ids[i]);a.remove(ids[i]);}
   for(int i=0;i<size;i++)if(!a.trees[ids[i]])a.put(ids[i],winner[i]);
   for(int i=0;i<size;i++)remember(ids[i],winner[i]);
   ++groupCounters->groupWins;groupCounters->groupGain+=incumbent-best;
   return true;
 }

const Move moves::group{[](Worker& w, const MoveTarget& t) {
    return w.groupSearch(t.net, t.deadline);
}};

} // namespace routing
