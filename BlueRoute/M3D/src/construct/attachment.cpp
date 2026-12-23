// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/construct/planning.hpp"
#include "routing/construct/skeleton.hpp"
#include "routing/core/geometry.hpp"
#include "routing/search/cut.hpp"

namespace routing {

void SkeletonBuilder::prepareGuide(){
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

void SkeletonBuilder::save(int n){
   if(find(modified.begin(),modified.end(),n)==modified.end()){
     modified.push_back(n);original[n]=a.trees[n];
   }
 }

void SkeletonBuilder::replace(int n,Edges edges){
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
   t->score=treeDelay(routingCase,n,t->edges,a.depth);
   for(auto [v,p]:t->edges)if(p>=0)t->space+=spaceCost(p,v);
   a.put(n,t);
 }

bool SkeletonBuilder::excluded(int v,int n)const{
   if((gates[v]>=0 && gates[v]!=n) || (provisional && (*provisional)[v]>=0))return true;
   return (pin[v]>=0 && pin[v]!=n) || (building && shaft[v]>=0 && shaft[v]!=n && pin[v]<0 && a.owner[v]<0 && (a.owner[v%WH+(pz[v]<L/2?0:L-1)*WH]<0 || pin[v%WH+(pz[v]<L/2?0:L-1)*WH]==shaft[v]));
 }

 // Search from the retained tree to a sink or the head of a detached subtree.
bool SkeletonBuilder::attachPath(int n,int target,int weight,bool cross,vector<int>&path){
   q.reset();
   auto heuristic=[&](int v){
     if(!building)return 8*lower(v,target);
     return guide[(pz[v]*L+pz[target])*WH+abs(py[v]-py[target])*W+abs(px[v]-px[target])];
   };
   int cap=(!building && a.owner[target]==n && share==8)?8*a.depth[target]+32:100000000;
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
     for(int i=0;i<6;++i){
       int v=adj[u][i];if(v<0 || q.closed[v]==q.epoch || denied[v]==bseq || excluded(v,n))continue;
       int m=a.owner[v],price=0;
       if(m==n && v!=target && removed[v]!=rseq)continue;
       if(m>=0 && m!=n){
         if(!cross || !movable(v))continue;
         int unit=shove;
         if(!building)unit=(shove*(2+estimate[v]))/8;
         else if((a.kid[v]-v)!=(v-a.parent[v]))unit=(unit+1)/2;
         price=1+unit*value(v)/weight;
         if(a.child[v]>1)price+=2*unit;
         if(protect && a.load[v]>1)price+=price*protect/4;
         if(a.owner[u]==m && protect)price=max(1,price/3);

       }
       int cost=i>=4?via*8:ld[z]*8+(((z+phase)%2)!=(i/2)?wrong:0);
       if(building){
         if(i>=4)cost+=viaExtra;
         else cost=layerCost(z,i/2)+demandPenalty(demand[u%WH][i/2],pressure,z);
         cost+=spatialFee(n,u,v,i,q.par[u]);
         if(geom && i<4 && !accessLayer(z) && !dieLayer(z) && dirPlan[z]!=i/2 &&
              rim[u%WH]<min(W,H)/5)cost-=wrong/2;
         if(drawTracks && i<4)cost+=trackNoise[z*max(W,H)+(i<2?py[v]:px[v])][i/2];
         if(halo[v]>=0 && halo[v]!=n)cost+=24;
         int face=(pz[v]<L/2?0:L-1)*WH+v%WH;
         if(pin[face]>=0 && pin[face]!=n)cost+=access;
       }
       q.push(v,u,base+cost+price,heuristic(v));
     }
   }
   return false;
 }

 // Move a fork together with short pieces of its incident chains. The parent
 // endpoint, all child endpoints and the rest of the donor tree stay fixed.
bool SkeletonBuilder::moveFork(int f,int m){
   if(pin[f]>=0 || a.child[f]<2 || a.parent[f]<0)return false;
   auto tree=a.trees[m];
   int length=min(7,radius),first=a.parent[f];
   vector<int> hole{f},tips;
   for(int k=1;k<length && a.interior(first);++k){hole.push_back(first);first=a.parent[first];}
   if(locked[first]==lseq)return false;
   for(auto [v,p]:tree->edges)if(p==f){
     int t=v;
     for(int k=1;k<length && a.interior(t);++k){hole.push_back(t);t=a.kid[t];}
     if(locked[t]==lseq)return false;
     tips.push_back(t);
   }
   if(hole.size()+tips.size()+1>=tree->edges.size())return false;
   sort(tips.begin(),tips.end(),[&](int x,int y){return a.load[x]>a.load[y];});
   for(int v:hole)a.owner[v]=-1;
   Edges patch{{first,-1}};vector<int> dist{0};
   for(int t:tips){
     q.reset();
     for(size_t j=0;j<patch.size();j++)q.push(patch[j].first,-1,dist[j],lower(patch[j].first,t));
     int u;
     while((u=q.pop())>=0 && u!=t){
       if(q.lo>lower(first,t)+length*10+18){u=-1;break;}
       for(int k=0;k<6;k++){
         int v=adj[u][k];
         if(v<0 || q.closed[v]==q.epoch || locked[v]==lseq)continue;
         if(v!=t && (a.owner[v]>=0 || excluded(v,m)))continue;
         if(abs(px[v]-px[f])>length+radius || abs(py[v]-py[f])>length+radius)continue;
         q.push(v,u,q.d[u]+delay(u,v),lower(v,t));
       }
     }
     if(u<0){
       for(auto [v,p]:patch)if(p>=0)a.owner[v]=-1;
       for(int v:tips)a.owner[v]=m;
       for(int v:hole)a.owner[v]=m;
       return false;
     }
     vector<int> path;
     for(int v=t;q.par[v]>=0;v=q.par[v])path.push_back(v);
     for(auto it=path.rbegin();it!=path.rend();++it){
       int v=*it;patch.emplace_back(v,q.par[v]);dist.push_back(q.d[v]);a.owner[v]=m;
     }
   }
   Edges e;
   for(int v:hole)a.owner[v]=-1;
   for(int v:tips)a.owner[v]=-1;
   for(auto edge:tree->edges){
     if(a.owner[edge.first]!=m)continue;
     e.push_back(edge);
     if(edge.first==first)e.insert(e.end(),patch.begin()+1,patch.end());
   }
   for(int v:tips)a.owner[v]=m;
   for(int v:hole)a.owner[v]=m;
   replace(m,move(e));return true;
 }

bool SkeletonBuilder::displace(int c,int m,int recursion,int protectedNet){
   if(inflight[m])return false;
   struct Guard{int &v;Guard(int &v):v(v){v=1;}~Guard(){v=0;}} guard(inflight[m]);

   if(!a.interior(c))return moveFork(c,m);
   int first=a.parent[c],last=a.kid[c],left=0,right=0;
   while(a.interior(first) && left<radius){first=a.parent[first];++left;}
   while(a.interior(last) && right<radius){last=a.kid[last];++right;}
   while(locked[first]==lseq && a.interior(first) && left<radius+14){first=a.parent[first];++left;}
   while(locked[last]==lseq && a.interior(last) && right<radius+14){last=a.kid[last];++right;}
   if(locked[first]==lseq || locked[last]==lseq){
     int fork=locked[first]==lseq?first:last;
     if(a.child[fork]>=2 && moveFork(fork,m))return a.owner[c]!=m;
     return false;
   }
   if(a.parent[first]<0 && a.child[last]==0 && (int)a.trees[m]->edges.size()==left+right+3)
     {if(left>0 && locked[a.kid[first]]!=lseq)first=a.kid[first];
      else if(right>0 && locked[a.parent[last]]!=lseq)last=a.parent[last];
      else return false;}
   vector<int> old;
   int x0=min(px[first],px[last]),x1=max(px[first],px[last]);
   int y0=min(py[first],py[last]),y1=max(py[first],py[last]);
   for(int v=a.parent[last];v!=first;v=a.parent[v]){
     old.push_back(v);a.owner[v]=-1;
     x0=min(x0,px[v]);x1=max(x1,px[v]);y0=min(y0,py[v]);y1=max(y1,py[v]);
   }
   x0-=radius;y0-=radius;x1+=radius;y1+=radius;
   q.reset();q.push(first,-1,0,lower(first,last));int u;
   while((u=q.pop())>=0 && u!=last){
     for(int k=0;k<6;k++){
       int v=adj[u][k];if(v<0 || q.closed[v]==q.epoch || locked[v]==lseq)continue;
       if(v!=last && excluded(v,m))continue;
       int penalty=0;
       if(v!=last && a.owner[v]>=0){
         int other=a.owner[v];
         if(!recursion || inflight[other] || other==active || other==protectedNet || !a.interior(v))continue;
         penalty=1+(estimate[v]+3)*a.load[v]/max(1,a.load[c]);
       }
       if(px[v]<x0 || px[v]>x1 || py[v]<y0 || py[v]>y1)continue;
       q.push(v,u,q.d[u]+delay(u,v)+penalty,lower(v,last));
     }
   }
   if(u<0){for(int v:old)a.owner[v]=m;return false;}
   vector<int> path;for(int v=last;v!=first;v=q.par[v])path.push_back(v);
   vector<int> occupied;
   for(int v:path)if(v!=last && a.owner[v]>=0 && a.owner[v]!=m)occupied.push_back(v);
   for(int v:path)locked[v]=lseq;
   // Nested shoves may use this donor's vacated cells. Its original tree is
   // part of the same transaction, even if a deeper repair later fails.
   save(m);
   for(int v:occupied){
     if(a.owner[v]>=0 && !displace(v,a.owner[v],max(0,recursion-1),m))return false;
   }
   Edges e;e.reserve(a.trees[m]->edges.size()+path.size());
   for(auto edge:a.trees[m]->edges){
     if(edge.first==last){
       int prev=first;for(auto it=path.rbegin();it!=path.rend();++it){e.emplace_back(*it,prev);prev=*it;}
     }else if(a.owner[edge.first]==m)e.push_back(edge);
   }
   replace(m,move(e));return true;
 }

 // The cutoff vertex stays the root of its downstream subtree. Its old chain
 // up to the nearest fork/pin can be reclaimed when choosing a new attachment.
bool SkeletonBuilder::branch(int n,int target,bool cross,int retries,bool improve){
   int weight=importance;active=n;
   ++rseq;++sseq;++bseq;
   auto old=a.trees[n];bool existing=a.owner[target]==n;
   if(existing){
     weight=a.load[target];if(weight<=0)return false;sub[target]=sseq;
     for(auto [v,p]:old->edges)if(p>=0 && sub[p]==sseq)sub[v]=sseq;
     int v=a.parent[target];
     while(v>=0 && a.interior(v)){removed[v]=rseq;v=a.parent[v];}
   }
   vector<int> released;
   if(existing)for(auto [v,p]:old->edges)if(removed[v]==rseq)released.push_back(v);
   int before=a.score;
   vector<int> path;
   for(int trial=0;trial<retries;++trial){
     bool canCross=cross && (improve || trial+1<retries);
     if(!attachPath(n,target,weight,canCross,path))return false;
     ++lseq;for(int v:path)locked[v]=lseq;
     int failed=-1;
     for(int v:released)a.owner[v]=-1;
     // Displace in traversal order. Successful local edits are rolled back
     // together if this path later proves infeasible or too expensive.
     for(int v:path){
       int m=a.owner[v];if(m<0 || m==n)continue;
       if(!displace(v,m,recursive)){failed=v;break;}
     }
     if(failed>=0){rollback();if(!released.empty()){a.remove(n);a.put(n,old);}denied[failed]=bseq;continue;}
     Edges e;e.reserve(old->edges.size()+path.size());
     for(auto edge:old->edges)if(sub[edge.first]!=sseq && removed[edge.first]!=rseq)e.push_back(edge);
     for(size_t i=1;i<path.size();++i)e.emplace_back(path[i],path[i-1]);
     for(auto edge:old->edges)if(sub[edge.first]==sseq && edge.first!=target)e.push_back(edge);
     replace(n,move(e));
     if(improve && a.score>=before){rollback();return false;}
     return true;
   }
   return false;
 }

} // namespace routing
