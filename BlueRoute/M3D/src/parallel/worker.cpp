// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/core/geometry.hpp"
#include "routing/parallel/worker.hpp"

namespace routing {

void Worker::prepareGuide(){
   guide.assign(L*L*WH,0);
   for(int z=0;z<L;z++)for(int dest=0;dest<L;dest++){
     int *g=guide.data()+(z*L+dest)*WH;
     fill(g,g+WH,100000000);
     for(int lo=0;lo<=min(z,dest);lo++)for(int hi=max(z,dest);hi<L;hi++){
       int cx=100000,cy=100000;
       for(int k=lo;k<=hi;k++){cx=min(cx,layerCost(k,0));cy=min(cy,layerCost(k,1));}
       int cv=(via*8+viaExtra)*(2*(hi-lo)-abs(z-dest));
       for(int y=0;y<H;y++)for(int x=0;x<W;x++)g[y*W+x]=min(g[y*W+x],cv+cx*x+cy*y);
     }
   }
 }

void Worker::save(int n){
   if(find(modified.begin(),modified.end(),n)==modified.end()){
     modified.push_back(n);original[n]=a.trees[n];
   }
 }

void Worker::replace(int n,Edges edges){
   // All consumers use parent-first edge order for loads, depths and patch IDs.
   // Most edits preserve it. Reorder only when a splice has put a child first.
   ++edgeEpoch;
   for(auto [v,p]:edges){
     if(p>=0 && edgeStamp[p]!=edgeEpoch){
       for(auto [child,parent]:edges)a.parent[child]=parent;
       Edges ordered;
       ordered.reserve(edges.size());
       ++edgeEpoch;
       vector<int> path;
       for(auto [child,parent]:edges){
         path.clear();
         for(int u=child;u>=0 && edgeStamp[u]!=edgeEpoch;u=a.parent[u]){
           edgeStamp[u]=edgeEpoch;
           path.push_back(u);
         }
         for(auto it=path.rbegin();it!=path.rend();++it)
           ordered.emplace_back(*it,a.parent[*it]);
       }
       edges.swap(ordered);
       break;
     }
     edgeStamp[v]=edgeEpoch;
   }
   save(n);a.remove(n);
   auto t=make_shared<Tree>();t->edges=move(edges);
   a.trees[n]=t;
   for(auto [v,p]:t->edges){
     a.owner[v]=n;a.parent[v]=p;a.child[v]=0;a.load[v]=terminal[v]==n;
     if(p>=0){
       ++a.child[p];a.kid[p]=v;a.depth[v]=a.depth[p]+delay(v,p);t->space+=spaceCost(p,v);
     }else a.depth[v]=0;
     if(a.load[v])t->score+=a.depth[v];
   }
   for(auto i=t->edges.rbegin();i!=t->edges.rend();++i)if(i->second>=0)a.load[i->second]+=a.load[i->first];
   a.score+=t->score;a.space+=t->space;

 }

} // namespace routing
