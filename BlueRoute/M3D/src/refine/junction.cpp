// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/refine/move.hpp"
#include "routing/core/geometry.hpp"
#include "routing/parallel/worker.hpp"
#include "routing/schedule/clock.hpp"
#include "routing/search/closure.hpp"

namespace routing {

bool Worker::slide(int center,int axis,int sign,int side){
   ++slideEpoch;++slideCalls;
   int strides[]={1,W,WH},sizes[]={W,H,L},coord[]={px[center],py[center],pz[center]};
   int lo[3],hi[3];
   for(int k=0;k<3;k++){
     int size=min(sizes[k],k==2?side:gridLength(side));
     lo[k]=max(0,min(sizes[k]-size,coord[k]-rnd(size)));
     hi[k]=lo[k]+size-1;
   }
   int stride=strides[axis],shift=sign*stride,b=(axis+1)%3,c=(axis+2)%3;
   static thread_local pmr::unsynchronized_pool_resource pool;
   pmr::monotonic_buffer_resource scratch(&pool);
   vector<SlideGroup> gs;vector<pair<int,int>> consecutive;
   vector<int> insideCount(N),owners;
   for(int j=lo[b];j<=hi[b];j++)for(int k=lo[c];k<=hi[c];k++){
     int base=j*strides[b]+k*strides[c],previous=-1;
     for(int t=lo[axis];t<=hi[axis];){
       int v=base+t*stride,n=a.owner[v];
       if(n<0){t++;continue;}
       int left=t,h=t;
       while(h<hi[axis]){
         int u=base+h*stride,next=u+stride;
         if(a.owner[next]!=n || (a.parent[u]!=next && a.parent[next]!=u))break;
         h++;
       }
       int g=gs.size();
       if(previous>=0 && gs[previous].hi+1==t)consecutive.emplace_back(previous,g);
       previous=g;gs.push_back({n,base,left,h,-1,-1,{0,0,0},pmr::vector<SlidePort>(&scratch)});
       if(!insideCount[n])owners.push_back(n);
       insideCount[n]+=h-t+1;
       for(;t<=h;t++){int z=base+t*stride;groupID[z]=g;groupStamp[z]=slideEpoch;edgeID[z]=0;}
     }
   }
   int variables=0;
   auto vertexGroup=[&](int v){return v<0 || groupStamp[v]!=slideEpoch?-1:groupID[v];};
   auto var=[&](int child,int parent,int pos,int n){
     if(pos==(sign>0?hi[axis]:lo[axis]) || parent<0 ||
        vertexGroup(child)<0 || vertexGroup(parent)<0 ||
        insideCount[n]==(int)a.trees[n]->edges.size())return 0;
     int &id=edgeID[child];if(!id)id=++variables;return id;
   };
   vector<pair<int,int>> displacement;
   for(int g=0;g<(int)gs.size();g++){
     auto &s=gs[g];
     for(int t=s.lo;t<=s.hi;t++){
       int v=s.base+t*stride,p=a.parent[v];
       if(vertexGroup(p)!=g){
         int id=var(v,p,t,s.n);s.entry=v;s.parent=p;s.input={t,id,0};
         if(id && axis==2)displacement.emplace_back(id,a.load[v]*(ld[t+sign]-ld[t]));
       }
       if(terminal[v]==s.n)s.out.push_back({t,0,1});
       for(int h:adj[v])if(h>=0 && a.owner[h]==s.n && a.parent[h]==v && vertexGroup(h)!=g)
         s.out.push_back({t,var(h,v,t,s.n),a.load[h]});
     }
     // Preserve the footprint at a dangling end that carries no sink.
     for(int endpoint:{s.lo,s.hi})if(s.input.at!=endpoint &&
       none_of(s.out.begin(),s.out.end(),[&](auto port){return port.at==endpoint;}))
       s.out.push_back({endpoint,0,0});
   }
   if(!variables)return false;
   int source=variables+1,inf=100000000;
   static thread_local Closure cut;cut.reset(source+1);vector<int> unary(source);
   for(auto [id,cost]:displacement)unary[id]+=cost;
   auto magnitude=[&](SlidePort u,SlidePort v,int cost){
     if(u.id==v.id || !cost)return;
     if(u.at!=v.at){
       int d=(u.at>v.at?1:-1)*sign*cost;unary[u.id]+=d;unary[v.id]-=d;
     }else{
       if(u.id)cut.arc(u.id,v.id,cost);
       if(v.id)cut.arc(v.id,u.id,cost);
     }
   };
   for(auto &s:gs){
     int cost=axis==2?via:ld[pz[s.entry]];
     for(auto p:s.out)magnitude(s.input,p,p.weight*cost);
   }
   // If the rear interval advances into the front interval, every port
   // on the touching front boundary has to advance too. ID zero is fixed.
   for(auto [low,high]:consecutive){
     auto &rear=gs[sign>0?low:high],&front=gs[sign>0?high:low];
     int rearPos=sign>0?rear.hi:rear.lo,frontPos=sign>0?front.lo:front.hi;
     auto constrain=[&](SlidePort r){
       if(!r.id || r.at!=rearPos)return;
       auto edge=[&](SlidePort f){if(f.at==frontPos && r.id!=f.id)cut.arc(r.id,f.id,inf);};
       edge(front.input);for(auto p:front.out)edge(p);
     };
     constrain(rear.input);for(auto p:rear.out)constrain(p);
   }
   bool promising=false;
   for(int v=1;v<=variables;v++){
     if(unary[v]>0)cut.arc(v,0,unary[v]);
     if(unary[v]<0){cut.arc(source,v,-unary[v]);promising=true;}
   }
   if(!promising)return false;
   cut.solve(source,0);
   auto shifted=[&](SlidePort p){return p.at+(cut.level[p.id]>=0?sign:0);};
   vector<Edges> edits(gs.size());
   vector<char> changed(N);
   for(int i=0;i<(int)gs.size();i++){
     auto &s=gs[i];int at=shifted(s.input),bottom=at,top=at;
     bool moved=at!=s.input.at;
     for(auto p:s.out){
       int t=shifted(p);moved|=t!=p.at;top=max(top,t);bottom=min(bottom,t);
     }
     if(!moved)continue;
     changed[s.n]=1;int v=s.base+at*stride;
     auto &e=edits[i];e.emplace_back(v,s.parent<0?-1:s.parent+(at-s.input.at)*stride);
     for(int t=at;t>bottom;t--)e.emplace_back(s.base+(t-1)*stride,s.base+t*stride);
     for(int t=at;t<top;t++)e.emplace_back(s.base+(t+1)*stride,s.base+t*stride);
   }
   vector<pair<int,Edges>> trees;
   for(int n:owners)if(changed[n]){
     Edges e;for(auto edge:a.trees[n]->edges){
       int g=vertexGroup(edge.first);
       if(g<0 || edits[g].empty())e.push_back(edge);
       else if(edge.first==gs[g].entry)e.insert(e.end(),edits[g].begin(),edits[g].end());
     }
     trees.emplace_back(n,move(e));
   }
   if(trees.empty())return false;
   int before=a.score;
   for(auto &it:trees){save(it.first);a.remove(it.first);}
   for(auto &it:trees)replace(it.first,move(it.second));
   if(a.score>=before){rollback();return false;}
   ++slideWins;slideGain+=before-a.score;return true;
 }

const Move moves::slide{[](Worker& w, const MoveTarget& t) {
    return w.slide(t.vertex < 0 ? nets[t.net].root : t.vertex, w.rnd(100)<55 ? 2 : w.rnd(2), w.rnd(2)?1:-1, 6+w.rnd(14));
}};

} // namespace routing
