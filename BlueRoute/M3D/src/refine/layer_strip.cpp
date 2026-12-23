// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/config/config.hpp"
#include "routing/core/geometry.hpp"
#include "routing/refine/push.hpp"
#include "routing/schedule/clock.hpp"
#include "routing/search/cut.hpp"

namespace routing {

void DirectedPush::planeSwap(int rx,int ry,int side,int field,int moveDim,int lead){
   ++permCalls;++permEpoch;auto &x=axes[moveDim];
   if(L<2)return;
   int lo,hi,x0,x1,y0,y1,z0=0,z1=L-1;
   if(rx>=0){
     x0=rx;y0=ry;x1=x0+side-1;y1=y0+side-1;
     if(moveDim<2){
       lo=clamp(coord(lead,moveDim)-w.rnd(2),0,x.size-2);
       if(moveDim==0){x0=lo;x1=lo+1;}else{y0=lo;y1=lo+1;}
     }else lo=clamp((L-1)/2+(w.rnd(4)?0:(w.rnd(2)?1:-1)),0,L-2);
   }else{
     int n=choose();auto &ps=x.netPorts[n];if(ps.empty())return;
     int p0=ps[w.rnd(ps.size())],z=x.port[p0].old,v=x.port[p0].child;
     int dir=(z<(L-1)*.5)?1:-1;
     if(z>0 && z<L-1 && !w.rnd(4))dir=-dir;
     lo=min(z,z+dir);int span=gridLength(4+w.rnd(15));
     x0=max(0,px[v]-span);x1=min(W-1,px[v]+span);
     y0=max(0,py[v]-span);y1=min(H-1,py[v]+span);
   }
   hi=lo+1;if(moveDim==2){z0=lo;z1=hi;}
   vector<int> ids,groups,root(1,0);
   auto idOf=[&](int p){return p<0 || permTag[p]!=permEpoch?0:permId[p];};
   auto findRoot=[&](int i){while(i!=root[i]){root[i]=root[root[i]];i=root[i];}return i;};
   auto unite=[&](int i,int j){
     i=findRoot(i);j=findRoot(j);
     if(i<j)root[j]=i;else root[i]=j;
   };
   for(int row=y0;row<=y1;row++)for(int col=x0;col<=x1;col++)for(int layer=z0;layer<=z1;layer++){
     int u=row*W+col+WH*layer;
     if(a.owner[u]<0)continue;
     int e=x.edge[u];if(e<0)continue;
     ids.push_back(e);permTag[e]=permEpoch;permId[e]=ids.size();root.push_back(ids.size());
     for(int g:x.port[e].group)if(permGroups[g]!=permEpoch){permGroups[g]=permEpoch;groups.push_back(g);}
   }
   if(ids.empty())return;
   for(int h:groups){
     auto &g=x.group[h];int lower=x.site[g.base+lo*x.stride],upper=x.site[g.base+hi*x.stride];
     if(lower<0 || upper<0 || lower==upper)continue;
     int first=-1;
     for(int a0:{lower,upper}){
       auto &b=x.group[a0];
       auto link=[&](int id){
         int j=idOf(id);if(first<0)first=j;else unite(first,j);
       };
       link(b.input);for(auto [id,weight]:b.ports)link(id);
     }
   }
   int m=ids.size();vector<int> comp(m+1),roots;
   for(int i=1;i<=m;i++){comp[i]=findRoot(i);if(comp[i]==i)roots.push_back(i);}
   if(roots.empty())return;
   vector<int> h(m+1),delta;vector<vector<pair<int,int>>> pairCost(m+1);
   auto posOf=[&](int e){return e<0?-1-e:x.port[e].old;};
   auto flip=[&](int at){return lo+hi-at;};
   for(int e:ids){
     int i=comp[idOf(e)],old=x.port[e].old;
     if(i && moveDim==2)h[i]+=a.load[x.port[e].child]*(ld[flip(old)]-ld[old]);
   }
   for(int g0:groups){
     auto &g=x.group[g0];int in=g.input<0?-1-coord(g.entry,moveDim):g.input;
     int i=comp[idOf(in)],s=posOf(in);
     for(auto [out,weight]:g.ports){
       int j=comp[idOf(out)],t=posOf(out),k=weight*(moveDim==2?via:ld[pz[g.entry]]);
       int orig=abs(s-t),di=i?k*(abs(flip(s)-t)-orig):0,dj=j?k*(abs(s-flip(t))-orig):0;
       if(i==j)continue; // flipping both keeps their distance unchanged
       if(i)h[i]+=di;if(j)h[j]+=dj;
       if(i && j){
         int interaction=-di-dj;
         if(interaction){pairCost[i].emplace_back(j,interaction);pairCost[j].emplace_back(i,interaction);}
       }
     }
   }
   // Binary quadratic via costs can be frustrated when packed tracks must
   // change layers together. Duplicate each variable and its complement.
   // The submodular cut gives a partial labeling; unresolved ports keep
   // their original track. Re-score the proposed assignment exactly.
   vector<unsigned char> best(m+1);
   int bestGain=0;
   vector<int> node(m+1);
   for(int k=0;k<(int)roots.size();k++)node[roots[k]]=2+2*k;
   CutGraph cut(2+2*roots.size());vector<int> unary(cut.head.size());
   auto product=[&](int p,int q,int c){unary[p]+=c;cut.edge(p,q,-c);};
   auto costs=h;
   if(field && moveDim<2){
     int runDim=1-moveDim;
     int source=coord(lead,moveDim),oldLayer=pz[lead];
     int middle=clamp(oldLayer<L/2?(L-1)/2:L/2,0,L-1);
     int center=coord(lead,runDim),half=4+w.rnd(max(2,side/2));
     for(int e:ids){
       int v=x.port[e].child,i=comp[idOf(e)];
       if(!i || pz[v]!=middle || x.port[e].old!=source || abs(coord(v,runDim)-center)>half)continue;
       costs[i]-=field;
     }
   }else if(field){
     // A temporary field rotates a connected band of tracks. The untouched
     // boundary and columns with fixed pin access constrain its extent.
     int dim=w.rnd(2),line=(dim?y0:x0)+side/4+w.rnd(max(1,side/2));
     int halfWidth=1+w.rnd(4),sourceLayer=lo+w.rnd(2);
     for(int e:ids){
       int v=x.port[e].child,i=comp[idOf(e)];
       int distance=abs((dim?py[v]:px[v])-line);
       if(i && distance<=halfWidth && (x.port[e].old==sourceLayer || distance<=1))
         costs[i]-=field;
     }
   }
   for(int i:roots){
     int a0=node[i],a1=a0+1;unary[a0]+=costs[i];unary[a1]-=costs[i];
     for(auto [j,c]:pairCost[i])if(j>i && c){
       int b0=node[j],b1=b0+1;
       if(c<0){
         product(a0,b0,c);product(a1,b1,c);unary[a1]-=c;unary[b1]-=c;
       }else{
         product(a0,b1,-c);product(b0,a1,-c);unary[a0]+=c;unary[b0]+=c;
       }
     }
   }
   for(int p=2;p<(int)unary.size();p++){
     if(unary[p]>0)cut.edge(p,1,unary[p]);else if(unary[p]<0)cut.edge(0,p,-unary[p]);
   }
   cut.solve();
   for(int i:roots)best[i]=cut.level[node[i]]>=0 && cut.level[node[i]+1]<0;
   for(int i:roots)if(best[i]){
     bestGain+=h[i];for(auto [j,c]:pairCost[i])if(j>i && best[j])bestGain+=c;
   }
   if(!field && bestGain>=0)return;
   axis=moveDim;sign=1;ax=&x;seed=-1;partial=false;focus=-1;
   ++epoch;ports.clear();touched.clear();netsTouched.clear();
   for(int e:ids)if(best[comp[idOf(e)]]){
     portMark[e]=epoch;x.port[e].at=flip(x.port[e].old);ports.push_back(e);
     for(int g:x.port[e].group)touch(g,1);
   }
   int change=collateral();
   if(!ports.empty() && (field || change<0) && change==bestGain){
     int moved=ports.size();
     if(commit(change)){++permWins;permGain-=change;if(field){++excited;excitedPorts+=moved;}}
   }
 }

void DirectedPush::layerStrip(){
   if(L>7 || L<2)return;
   ++loomTries;auto &zaxis=axes[2];int n=choose();auto &np=zaxis.netPorts[n];if(np.empty())return;
   int center=-1,maxRank=-1;
   for(int j=0;j<8;j++){
     int e=np[w.rnd(np.size())],z=zaxis.port[e].old;int rank=(1+w.rnd(8))*(1+ld[z]-*min_element(ld.begin(),ld.end()));
     if(rank>maxRank){maxRank=rank;center=e;}
   }
   int site=zaxis.port[center].child,dim=px[a.parent[site]]==px[site]?1:0;
   int step=dim?W:1,length=dim?H:W,at=coord(site,dim),cell=site%WH-at*step;
   int first=max(0,at-2-w.rnd(18)),last=min(length-1,at+2+w.rnd(18));
   if(last-first<2)return;
   struct State{int key,cost,prev;};
   struct PinPort{int side,index,old,weight;};
   struct SliceGroup{PinPort input;vector<PinPort> out;};
   int maxShift=1+w.rnd(L-1),beam=config.LOOMBEAM,work=0;
   vector<vector<State>> history{{{0,0,-1}}};vector<vector<int>> boundaries;
   for(int col=first;col<=last;col++){
     int base=cell+col*step;
     vector<int> left=boundaries.empty()?vector<int>{}:boundaries.back(),right,groups;
     for(int z=0;z<L;z++){
       int v=base+z*WH,g=zaxis.site[v];if(g<0)continue;
       if(groups.empty() || groups.back()!=g)groups.push_back(g);
       if(col==last)continue;
       int adjv=v+step;
       if(a.owner[v]>=0 && a.owner[adjv]==a.owner[v]){
         int child=a.parent[v]==adjv?v:a.parent[adjv]==v?adjv:-1;
         if(child>=0)right.push_back(zaxis.edge[child]);
       }
     }
     auto pinPort=[&](int id,int weight){
       int z=id<0?-1-id:zaxis.port[id].old;PinPort p{0,0,z,weight};if(id<0)return p;
       for(int j=0;j<(int)left.size();j++)if(left[j]==id){p.side=-1;p.index=j;return p;}
       for(int j=0;j<(int)right.size();j++)if(right[j]==id){p.side=1;p.index=j;return p;}
       return p;
     };
     vector<SliceGroup> gs;array<int,7> belongs{};
     for(int g0:groups){
       auto &g=zaxis.group[g0];auto in=pinPort(g.input<0?-1-pz[g.entry]:g.input,0);
       if(in.side==1)belongs[in.index]=gs.size();
       gs.push_back({in,{}});
       for(auto [e,wt]:g.ports){
         auto p=pinPort(e,wt);if(p.side==1)belongs[p.index]=gs.size()-1;gs.back().out.push_back(p);
       }
     }
     vector<State> next;unordered_map<int,int> slot;
     int original=0;for(int k=0;k<(int)right.size();k++)original|=zaxis.port[right[k]].old<<(3*k);
     int maskAll=(1<<L)-1;
     int prevIndex=0;
     for(auto &prev:history.back()){
       array<int,7> cover{},fixed{},value{};
       bool ok=true;
       auto fixedLevel=[&](PinPort const &p){return p.side<0?(prev.key>>(3*p.index))&7:p.old;};
       auto interval=[](int mask){
         if(!mask)return 0;
         int lo=__builtin_ctz((unsigned)mask),hi=32-__builtin_clz((unsigned)mask);
         return (1<<hi)-(1<<lo);
       };
       int freeSlots=maskAll;
       for(int j=0;j<(int)gs.size();j++){
         auto add=[&](PinPort const &p){if(p.side!=1)fixed[j]|=1<<fixedLevel(p);};
         add(gs[j].input);for(auto &p:gs[j].out)add(p);
         cover[j]=interval(fixed[j]);if(cover[j]&~freeSlots){ok=false;break;}freeSlots^=cover[j];
       }
       if(!ok){++prevIndex;continue;}
       auto solve=[&](auto&&self,int k,int key,int occupied,int wires,int planar)->void{
         if(++work>settingLimit)return;
         if(k==(int)right.size()){
           int cost=prev.cost+planar;
           for(auto &g:gs){
             auto level=[&](PinPort const&p){return p.side==1?value[p.index]:fixedLevel(p);};
             int entry=level(g.input);for(auto &p:g.out)cost+=via*p.weight*abs(level(p)-entry);
           }
           auto [it,inserted]=slot.emplace(key,next.size());
           if(inserted)next.push_back({key,cost,prevIndex});
           else if(next[it->second].cost>cost)next[it->second]={key,cost,prevIndex};
           return;
         }
         int e=right[k],was=zaxis.port[e].old,j=belongs[k],prior=cover[j],other=occupied^prior;
         int radius=right.size()>=5?min(2,maxShift):maxShift;
         for(int z=max(0,was-radius);z<=min(L-1,was+radius);z++){
           if(wires&(1<<z))continue;
           int fill=interval(prior|(1<<z));if(fill&other)continue;
           value[k]=z;cover[j]=fill;
           self(self,k+1,key|(z<<(3*k)),other|fill,wires|(1<<z),planar+ld[z]*a.load[zaxis.port[e].child]);
           cover[j]=prior;
         }
       };
       solve(solve,0,0,maskAll^freeSlots,0,0);++prevIndex;
       if(work>settingLimit)return;
     }
     if(next.empty())return;
     if((int)next.size()>beam){
       auto orig=slot.find(original);
       State keep=orig==slot.end()?next.front():next[orig->second];
       auto cmp=[&](State const &a,State const &b){return a.cost<b.cost || (a.cost==b.cost && a.key<b.key);};
       nth_element(next.begin(),next.begin()+beam,next.end(),cmp);next.resize(beam);
       if(none_of(next.begin(),next.end(),[&](auto &x){return x.key==keep.key;}))next.back()=keep;
     }
     boundaries.push_back(move(right));history.push_back(move(next));
   }
   axis=2;sign=1;ax=&zaxis;focus=-1;partial=false;seed=-1;
   ++epoch;ports.clear();touched.clear();netsTouched.clear();int index=0;
   for(int i=(int)boundaries.size()-1;i>=0;i--){
     auto &s=history[i+1][index];index=s.prev;
     for(int k=0;k<(int)boundaries[i].size();k++){
       int id=boundaries[i][k],at=(s.key>>(3*k))&7;auto &p=zaxis.port[id];
       if(at==p.old)continue;
       portMark[id]=epoch;p.at=at;ports.push_back(id);
       for(int g:p.group)touch(g,1);
     }
   }
   if(ports.empty())return;
   int d=collateral();
   if(d<0 && commit(d)){++loomWins;loomGain-=d;}
 }

} // namespace routing
