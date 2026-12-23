// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/refine/move.hpp"
#include "routing/core/geometry.hpp"
#include "routing/parallel/worker.hpp"
#include "routing/schedule/clock.hpp"

namespace routing {

int Worker::pickAnchor(int n,int seed,int side){
   side=gridLength(side);
   auto &net=nets[n];auto &e=a.trees[n]->edges;
   int winner=seed,best=-1;
   for(int j=0;j<9;j++){
     int tail=j==0 && seed>=0 && a.owner[seed]==n?seed:e[rnd(e.size())].first;
     int head=tail,mid=tail,hops=0,radius=side/2+1;
     while(a.parent[head]>=0 && hops<side*2){
       int p=a.parent[head];
       if(abs(px[p]-px[tail])>=side || abs(py[p]-py[tail])>=side)break;
       head=p;++hops;
     }
     for(int h=0;h<hops/2;h++)mid=a.parent[mid];
     int excess=(a.depth[tail]-a.depth[head]-lower(tail,head))*a.load[tail];
     int occupied=0;
     for(int z=max(0,L/2-1);z<=L/2;z++){
       int u=mid%WH+z*WH;
       for(int t:adj[u])if(t>=0 && a.owner[t]>=0)occupied++;
     }
     int value=excess*(8+occupied)+rnd(24);
     if(value>best){winner=mid;best=value;}
   }
   return winner;
 }

bool Worker::tryBid(double temp){
   ++bidCalls;
   if(bids.empty())return false;
   int k=min(rnd(bids.size()),rnd(bids.size()));
   auto bid=bids[k];int n=bid.n;
   if(bid.target->score>=a.trees[n]->score)return false;
   int before=a.score,blocked=0;
   vector<int> cells;cells.reserve(bid.target->edges.size());
   ++lseq;int clash=-1,bestDir=0;
   for(auto [v,p]:bid.target->edges){
     if(a.owner[v]>=0 && a.owner[v]!=n){
       if(pin[v]>=0)return false;
       if(!rnd(++blocked)){clash=v;bestDir=p>=0 && px[v]!=px[p]?1:0;}
     }
     cells.push_back(v);locked[v]=lseq;
   }
   if(blocked>36)return false;
   save(n);a.remove(n);active=n;
   for(int i=0;i<2 && clash>=0 && !rnd(2);i++){
     if(!cutWindow(clash,8+rnd(9),(i+bestDir)%2,n))break;
     clash=-1;for(int v:cells)if(a.owner[v]>=0){clash=v;break;}
   }
   if(clash>=0 && clearCorridor(n,cells)>=0){rollback();return false;}
   a.put(n,bid.target);
   if(a.score-before>12+4*temp){rollback();return false;}
   windowOwners=modified;forget();++bidFits;bidSaved+=before-a.score;return true;
 }

bool Worker::tightTree(int n,int wireCost,int wrongCost,int zplane){
   auto &net=nets[n];if(net.sink.size()>60)return false;
   int root=net.root,todo=net.sink.size(),iter=rnd(6);
   int maxX=px[root],minX=maxX,maxY=py[root],minY=maxY;
   for(auto [v,p]:a.trees[n]->edges){
     maxX=max(maxX,px[v]);minX=min(minX,px[v]);maxY=max(maxY,py[v]);minY=min(minY,py[v]);
   }
   int margin=3+rnd(4);
   {long pr=0;for(auto [v,p]:a.trees[n]->edges)pr+=ld[pz[v]]-ld[L/2];margin+=normExtra(pr);}
   minX-=margin;maxX+=margin;minY-=margin;maxY+=margin;
   auto cost=[&](int u,int v,int k){
     return 4*delay(u,v)+wireCost+(k<4 && k/2!=(pz[v]+zplane)%2?wrongCost:0);
   };
   q.reset();q.push(root,-1,0,0);visited.clear();
   while(todo){
     int u=q.pop();if(u<0)return false;
     visited.push_back(u);sinksBelow[u]=0;
     if(terminal[u]==n && --todo==0)break;
     for(int j=0;j<6;j++){
       int k=(j+iter)%6,v=rotatedSteps[u][j+iter].to;
       if(v<0 || q.closed[v]==q.epoch || (pin[v]>=0 && pin[v]!=n) ||
          (a.owner[v]>=0 && a.owner[v]!=n) || px[v]<minX || px[v]>maxX || py[v]<minY || py[v]>maxY)continue;
       q.push(v,u,q.d[u]+cost(u,v,k),0);
     }
   }
   for(size_t i=0;i<net.sink.size();i++)sinksBelow[net.sink[i]]=1ULL<<i;
   for(auto it=visited.rbegin();it!=visited.rend();it++){
     int u=*it;if(!sinksBelow[u])continue;
     for(int k=0;k<6;k++){
       int p=adj[u][k];if(p>=0 && q.closed[p]==q.epoch && q.d[p]+cost(p,u,k)==q.d[u])sinksBelow[p]|=sinksBelow[u];
     }
   }
   int move=rnd(5);denseCost[root]=0;
   for(int u:visited)if(u!=root && sinksBelow[u]){
     int best=1000000000;
     for(int j=0;j<6;j++){
       int k=(j+iter)%6,p=adj[u][k];
       if(p<0 || q.closed[p]!=q.epoch || q.d[p]+cost(p,u,k)!=q.d[u])continue;
       int score=denseCost[p]+(48+spaceCost(p,u)+move*(a.owner[u]!=n))/__builtin_popcountll(sinksBelow[u]);
       if(score<best){best=score;q.par[u]=p;}
     }
     denseCost[u]=best;
   }
   ++lseq;locked[root]=lseq;Edges edges{{root,-1}};
   for(int t:net.sink){
     size_t first=edges.size();
     for(int u=t;locked[u]!=lseq;u=q.par[u]){locked[u]=lseq;edges.emplace_back(u,q.par[u]);}
     reverse(edges.begin()+first,edges.end());
   }
   int before=a.score;replace(n,std::move(edges));
   if(a.score<before)return true;
   rollback();return false;
 }

const Move moves::tight{[](Worker& w, const MoveTarget& t) {
    return w.tightTree(t.net, w.rnd(4), w.rnd(8), w.rnd(2));
}};

const Move moves::relayer{[](Worker& w, const MoveTarget& t) {
    return w.relayer(t.net);
}};

} // namespace routing
