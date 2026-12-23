// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/refine/move.hpp"
#include "routing/core/geometry.hpp"
#include "routing/parallel/worker.hpp"

namespace routing {

 // Rebuild just the selected net. A transaction retains the earliest version
 // of every collateral chain owner across all sink insertions.
bool Worker::rebuild(int n,bool cross){
   int before=energy();
   vector<Ptr> snapshot=a.trees;
   replace(n,{{nets[n].root,-1}});forget();
   vector<int> order=nets[n].sink;shuffle(order.begin(),order.end(),rng);
   bool ok=true;
   if(rnd(3)==0)for(auto g:plans[n]){
     int v=waypoint(n,g);if(v<0 || a.owner[v]==n)continue;
     importance=g.weight;
     if(branch(n,v,cross,2,false))forget();
   }
   importance=1;
   for(int t:order){
     if(a.owner[t]==n)continue;
     if(!branch(n,t,cross,cross?5:1,false)){ok=false;break;}
     forget();
   }
   prune(n);forget();
   for(int m=0;m<N;m++)if(snapshot[m]!=a.trees[m]){
     modified.push_back(m);original[m]=move(snapshot[m]);
   }
   if(!ok || energy()>before+8*threshold){rollback();return false;}
   return true;
 }

const Move moves::rebuild{[](Worker& w, const MoveTarget& t) {
    return w.rebuild(t.net, t.cross);
}};

} // namespace routing
