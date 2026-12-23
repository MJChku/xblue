// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/search/group_mask.hpp"
#include "routing/core/layout.hpp"
#include "routing/search/lifo_buckets.hpp"
#include "routing/search/ticket_buckets.hpp"
#include "routing/search/compact_wave.hpp"
#include "routing/core/types.hpp"
#include "routing/schedule/clock.hpp"

namespace routing {

// Padded indices remove board-edge branches. A target stores the same
// integer bound as the original queue for every valid site.
struct FailureEnvelope {
    struct Block {int first,end,cell,minimum;};
    once_flag initialized;
    vector<int> cost;
    vector<Block> blocks;
    void build(int net,const vector<int>& index);
};

struct WaveGrid {
 int stride=0,plane=0,size=0,dir[12]{};
 vector<int> index,original,row,first;
 vector<unsigned short> planar;
 vector<int> layer;vector<array<int,12>> step;
 vector<vector<unsigned short>> lowerTo;
 unique_ptr<FailureEnvelope[]> failureEnvelopes;
 void init();
};

// Padded indices remove board-edge branches. A target stores the same
// integer bound as the original queue for every valid site.
inline WaveGrid waveGrid;

struct PackedWave {
 const int inf=0x3fffffff;
 struct Ticket{int v,next;};
 vector<int> freeCost,dist,parent,owner,entry,head,physical;
 vector<Ticket> tickets;
 TicketBuckets buckets;
 CompactWave compact;
 GroupMask groupMask;
 bool small=false;
 int maxStep=0;
 vector<int> chargeTable;
 const Layout* board=nullptr;
 const vector<int>* bans=nullptr;
 int net=0,banId=0,fee=0;
 vector<unsigned> maskTag,distanceTag,haloTag;
 unsigned maskEpoch=0,pathEpoch=0;
 template<bool charged> void prepare(const Layout &a,int n,const vector<int> &group,const vector<int> &ban,int stamp,int toll){
   workClock.units+=V/32;
   auto &g=waveGrid;
   if(freeCost.empty()){
     maxStep=max(via,*max_element(ld.begin(),ld.end()));
     freeCost.assign(g.size,-1);dist=freeCost;parent.resize(g.size);owner.resize(g.size);
     entry.resize(g.size);physical.resize(g.size);
     maskTag.resize(g.first.size());distanceTag.resize(g.first.size());haloTag.resize(g.first.size());
   }
   board=&a;bans=&ban;net=n;banId=stamp;fee=toll;
   if constexpr(charged){
     small=N<=INT16_MAX && toll>=0 && toll<INT16_MAX-8;
     if(small)compact.prepare(g,a,n,group,ban,stamp,toll);
   }
   chargeTable.resize(group.size()+1);
   for(size_t i=0;i<group.size();++i)chargeTable[i+1]=group[i]<0;
   if(++maskEpoch==0){fill(maskTag.begin(),maskTag.end(),0);++maskEpoch;}
 }
 // Rows are immutable for all sinks of this preparation. Eagerly initialize
 // the one-cell halo of each expanded row before its first relaxation.
 template<bool charged> void loadRow(int row){
   if(distanceTag[row]==pathEpoch)return;
   distanceTag[row]=pathEpoch;
   auto &g=waveGrid;
   int v=g.first[row];if(v<0)return;
   int p=g.index[v];
   if constexpr(!charged){groupMask.distances(v,W,dist.data()+p);return;}
   if(maskTag[row]!=maskEpoch){
     maskTag[row]=maskEpoch;
     #pragma omp simd
     for(int x=0;x<W;++x){
       int m=board->owner[v+x];bool foreign=chargeTable[max(-1,m)+1];
       bool legal=(*bans)[v+x]!=banId && (pin[v+x]<0 || pin[v+x]==net) && (charged || !foreign);
       freeCost[p+x]=legal?inf:-1;
       if(charged){owner[p+x]=foreign?m:-1;entry[p+x]=foreign?fee+min(8,board->load[v+x]):0;}
     }
   }
   copy_n(freeCost.data()+p,W,dist.data()+p);
 }
 template<bool charged> bool path(const Edges &sources,const vector<int> &depth,int t,int ceiling,int rotation,int toll,int limit){
   auto &g=waveGrid;const unsigned short *h=g.lowerTo[t].data();
   // Charged prices are nonnegative. An expanded g never exceeds the cap,
   // so this also bounds every physical label and the next relaxed cost.
   if constexpr(charged){
     if(small && int64_t(ceiling)+maxStep+toll+9<INT16_MAX &&
        all_of(sources.begin(),sources.end(),[&](auto edge){return unsigned(depth[edge.first])<INT16_MAX;}))
       return compact.path(g,sources,depth,t,ceiling,rotation,toll,limit,parent);
   }
   if(++pathEpoch==0){
     fill(distanceTag.begin(),distanceTag.end(),0);fill(haloTag.begin(),haloTag.end(),0);++pathEpoch;
   }
   int goal=g.index[t],viable=0;
   buckets.reset(ceiling);
   auto push=[&](int v,int from,int cost,int physicalCost){
     if(cost>=dist[v])return;
     int key=cost+h[v];if(!charged && key>ceiling)return;
     if(charged){
       if(dist[v]!=inf)viable-=physical[v]+h[v]<=limit;
       physical[v]=physicalCost;viable+=physicalCost+h[v]<=limit;
     }
     dist[v]=cost;parent[v]=from;
     buckets.push(v,key);
   };
   buckets.reserveBatch(sources.size());
   for(auto [v,p]:sources){
     int cell=g.index[v];loadRow<charged>(g.row[cell]);dist[cell]=inf;push(cell,-1,depth[v],depth[v]);
     if(charged)dist[cell]=(-2147483647-1);
   }
   const int *directions=g.dir+rotation;
   uint64_t pops=0;
   for(int u;(u=buckets.pop())>=0;){
     ++pops;int du=dist[u],lo=buckets.low;
     if(charged && du==(-2147483647-1))du=lo-h[u];
     else if(du<0)continue;
     if(u==goal){workClock.units+=pops;return true;}
     if(charged && (lo>ceiling || !viable)){workClock.units+=pops;return false;}
     int row=g.row[u];
     if(haloTag[row]!=pathEpoch){
       haloTag[row]=pathEpoch;loadRow<charged>(row-1);loadRow<charged>(row+1);
       loadRow<charged>(row-H-2);loadRow<charged>(row+H+2);
     }
     int real=charged?physical[u]:0;
     if(charged)viable-=real+h[u]<=limit;
     dist[u]=~du;
     const int *steps=g.step[g.layer[u]].data()+rotation;int m=charged?owner[u]:-1;
     buckets.reserveBatch(6);
     #pragma GCC unroll 6
     for(int k=0;k<6;k++){
       int v=u+directions[k],d=du+steps[k];
       if(d>=dist[v])continue;
       if(charged)d+=entry[v]-(m>=0 && m==owner[v]?toll-1:0);
       push(v,u,d,real+steps[k]);
     }
   }
   workClock.units+=pops;return false;
 }
};

struct Search {
 vector<int> stamp,d,par,closed;
 vector<vector<int>> q;
 vector<unsigned long long> nonempty=vector<unsigned long long>(64);
 vector<int> generations=vector<int>(64);
 int epoch=0,lo=0,hi=0;
 Search():stamp(V),d(V),par(V),closed(V),q(4096){}
 void reset(){
   if(!true && hi>=lo)for(int i=lo;i<=hi;i++)q[i].clear();
   epoch++;lo=100000000;hi=-1;
 }
 void push(int v,int p,int g,int h){
   if(stamp[v]==epoch && g>=d[v])return;
   stamp[v]=epoch;d[v]=g;par[v]=p;int f=g+h;
   if(f>=(int)q.size())q.resize(max(f+1,(int)q.size()*2));
   if(true){
     unsigned block=unsigned(f)>>6;
     if(block>=nonempty.size()){nonempty.resize((q.size()+63)/64);generations.resize(nonempty.size());}
     unsigned long long bit=1ULL<<(f&63);
     if(generations[block]!=epoch){generations[block]=epoch;nonempty[block]=0;}
     if(!(nonempty[block]&bit)){nonempty[block]|=bit;q[f].clear();}
   }
   q[f].push_back(v); lo=min(lo,f);hi=max(hi,f);
 }
 int pop(){++workClock.units;return popUnmetered();}
 int popUnmetered(){
   if(true){
     while(lo<=hi){
       unsigned block=unsigned(lo)>>6;
       auto live=generations[block]==epoch?nonempty[block]:0ULL;
       if(!live){lo=(block+1)*64;continue;}
       lo=block*64+__builtin_ctzll(live);
       auto &bucket=q[lo];int u=bucket.back();bucket.pop_back();
       if(bucket.empty())nonempty[block]=live&(live-1);
       if(closed[u]==epoch)continue;
       closed[u]=epoch;return u;
     }
     lo=hi<0?100000000:hi+1;
     return -1;
   }
   while(lo<=hi){auto &bucket=q[lo];
     if(bucket.empty()){++lo;continue;}
     int u=bucket.back();bucket.pop_back();
     if(closed[u]==epoch)continue;
     closed[u]=epoch;return u;
   }return -1;
 }
};

} // namespace routing
