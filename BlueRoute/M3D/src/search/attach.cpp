// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/core/geometry.hpp"
#include "routing/parallel/worker.hpp"
#include "routing/search/wave.hpp"

namespace routing {

bool Worker::attachPlain(int n,int target,int weight,bool cross,vector<int>&path){
   bool metered=config.ATTACHWAVE && !repairGrid.index.empty();
   if((!waveGrid.index.empty() || metered) && weight>0 && all_of(a.trees[n]->edges.begin(),a.trees[n]->edges.end(),[&](auto e){int v=e.first;return sub[v]==sseq || removed[v]==rseq || (a.owner[v]==n && v!=target); })){
     if(metered && !repairGrid.lowerTo.empty() && !repairGrid.lowerTo[target].empty())
       return cross?packedAttach<true,true,true>(repairGrid,n,target,weight,path):
                    packedAttach<false,true,true>(repairGrid,n,target,weight,path);
     if(metered)return cross?packedAttach<true,false,true>(repairGrid,n,target,weight,path):
                             packedAttach<false,false,true>(repairGrid,n,target,weight,path);
     bool pinTarget=!waveGrid.lowerTo[target].empty();
     if(cross)return pinTarget?packedAttach<true,true>(waveGrid,n,target,weight,path):packedAttach<true,false>(waveGrid,n,target,weight,path);
     return pinTarget?packedAttach<false,true>(waveGrid,n,target,weight,path):packedAttach<false,false>(waveGrid,n,target,weight,path);
   }

   q.reset();
   auto heuristic=[&](int v){
     if(!building)return 8*lower(v,target);
     return 8*lower(v,target);
   };
   int cap=(!building && a.owner[target]==n && share==8)?8*a.depth[target]+32+(jitter+bias*4)*(8+abs(px[target]-px[nets[n].root])+abs(py[target]-py[nets[n].root])):100000000;
   for(auto [v,p]:a.trees[n]->edges){
     if(sub[v]==sseq || removed[v]==rseq)continue;
     q.push(v,-1,share*a.depth[v],heuristic(v));
   }
   int u;
   while((u=q.pop())>=0){
     if(q.lo>cap)return false;
     if(u==target){
       path.clear();for(int v=u;v!=-1;v=q.par[v])path.push_back(v);
       reverse(path.begin(),path.end());return true;
     }
     int z=pz[u],base=q.d[u];
     for(int k=0;k<6;++k){
       int i=k+rotation;if(i>=6)i-=6;
       int v=rotatedSteps[u][k+rotation].to;if(v<0 || q.closed[v]==q.epoch || denied[v]==bseq || (pin[v]>=0 && pin[v]!=n))continue;
       int m=a.owner[v],price=0;
       if(m==n && v!=target && removed[v]!=rseq)continue;
       if(m>=0 && m!=n){
         if(!cross || (!a.interior(v) && (!joint || pin[v]>=0)))continue;
         int unit=shove;
         unit=(shove*(2+estimate[v]))/8;
         if(joint && a.owner[u]==m && (a.parent[u]==v || a.parent[v]==u))unit/=3;
         if(joint && !a.interior(v))unit+=24;
         price=1+unit*a.load[v]/weight;
       }
       int cost=i>=4?via*8:ld[z]*8+(((z+phase)%2)!=(i/2)?wrong:0);
       if(jitter){
         unsigned h=unsigned(v)*2654435761u^noise;h=(h^(h>>16))*2246822519u;
         cost+=int(h>>28)*jitter/8;
       }
       int g=base+cost+price;
       if(q.stamp[v]!=q.epoch || g<q.d[v])q.push(v,u,g,heuristic(v));
     }
   }
   return false;
 }

bool Worker::attachPath(int n,int target,int weight,bool cross,vector<int>&path){
   if(true && !building && !thermalLayer && !shadowFee && !bias && kickCenter<0)return attachPlain(n,target,weight,cross,path);
   if(config.EXTENDWAVE && !building && (!repairGrid.index.empty() || !waveGrid.index.empty()) && weight>0 &&
      all_of(a.trees[n]->edges.begin(),a.trees[n]->edges.end(),[&](auto e){
        int v=e.first;return sub[v]==sseq || removed[v]==rseq || (a.owner[v]==n && v!=target);
      }) && (!thermalLayer || all_of(ld.begin(),ld.end(),[&](int cost){return 8*cost+thermalLayer*(cost-ld[L/2])>=0;}))){
     if(!waveGrid.index.empty()){
       if(!waveGrid.lowerTo[target].empty())
         return cross?packedAttach<true,true,true,true>(waveGrid,n,target,weight,path):
                      packedAttach<false,true,true,true>(waveGrid,n,target,weight,path);
       return cross?packedAttach<true,false,true,true>(waveGrid,n,target,weight,path):
                    packedAttach<false,false,true,true>(waveGrid,n,target,weight,path);
     }
     if(!repairGrid.lowerTo.empty() && !repairGrid.lowerTo[target].empty())
       return cross?packedAttach<true,true,true,true>(repairGrid,n,target,weight,path):
                    packedAttach<false,true,true,true>(repairGrid,n,target,weight,path);
     return cross?packedAttach<true,false,true,true>(repairGrid,n,target,weight,path):
                  packedAttach<false,false,true,true>(repairGrid,n,target,weight,path);
   }
   q.reset();
   auto heuristic=[&](int v){
     if(!building)return 8*lower(v,target);
     return 8*lower(v,target);
   };
   int cap=(!building && a.owner[target]==n && share==8)?8*a.depth[target]+32+(jitter+bias*4)*(8+abs(px[target]-px[nets[n].root])+abs(py[target]-py[nets[n].root])):100000000;
   for(auto [v,p]:a.trees[n]->edges){
     if(sub[v]==sseq || removed[v]==rseq)continue;
     q.push(v,-1,share*a.depth[v],heuristic(v));
   }
   int u;
   while((u=q.pop())>=0){
     if(q.lo>cap)return false;
     if(u==target){
       path.clear();for(int v=u;v!=-1;v=q.par[v])path.push_back(v);
       reverse(path.begin(),path.end());return true;
     }
     int z=pz[u],base=q.d[u];
     for(int k=0;k<6;++k){
       int i=k+rotation;if(i>=6)i-=6;
       int v=adj[u][i];if(v<0 || q.closed[v]==q.epoch || denied[v]==bseq || excluded(v,n))continue;
       if(kickCenter>=0 && v!=target && pin[v]<0 && pz[v]==pz[kickCenter] &&
          abs(px[v]-px[kickCenter])<=kickRadius && abs(py[v]-py[kickCenter])<=kickRadius)continue;
       int m=a.owner[v],price=0;
       if(m==n && v!=target && removed[v]!=rseq)continue;
       if(m>=0 && m!=n){
         if(!cross || (!a.interior(v) && (!joint || pin[v]>=0)))continue;
         int unit=shove;
         if(!building)unit=(shove*(2+estimate[v]))/8;
         else if((a.kid[v]-v)!=(v-a.parent[v]))unit=(unit+1)/2;
         if(joint && !building && a.owner[u]==m && (a.parent[u]==v || a.parent[v]==u))unit/=3;
         if(joint && !a.interior(v))unit+=24;
         price=1+unit*a.load[v]/weight;
       }
       int cost=i>=4?via*8:ld[z]*8+(((z+phase)%2)!=(i/2)?wrong:0);
       if(building){
         if(i>=4)cost+=viaExtra;
         else cost=layerCost(z,i/2)+demandPenalty(demand[u%WH][i/2],pressure,z);
         if(halo[v]>=0 && halo[v]!=n)cost+=24;
         int face=(pz[v]<L/2?0:L-1)*WH+v%WH;
         if(pin[face]>=0 && pin[face]!=n)cost+=access;
       }
       if(thermalLayer)cost+=i<4?thermalLayer*(ld[z]-ld[L/2]):thermalLayer/2;
       if(shadowFee && shadow[v]==shadowEpoch)cost+=shadowFee;
       if(bias)cost+=bias*spaceCost(u,v)/weight;
       if(jitter){
         unsigned h=unsigned(v)*2654435761u^noise;h=(h^(h>>16))*2246822519u;
         cost+=int(h>>28)*jitter/8;
       }
       q.push(v,u,base+cost+price,heuristic(v));
     }
   }
   return false;
 }

int Worker::waypoint(int n,Waypoint g){
   int best=-1,penalty=1000000;
   for(int y=max(0,g.y-2);y<=min(H-1,g.y+2);y++)for(int x=max(0,g.x-2);x<=min(W-1,g.x+2);x++)
     for(int z=0;z<L;z++){
       int v=(z*H+y)*W+x;
       if(excluded(v,n) || (a.owner[v]>=0 && a.owner[v]!=n))continue;
       int val=abs(g.y-y)*9+abs(g.x-x)*9+ld[z]*4;
       for(int u:adj[v])if(u<0 || (a.owner[u]>=0 && a.owner[u]!=n))val+=3;
       if(val<penalty){best=v;penalty=val;}
     }
   return best;
 }

} // namespace routing
