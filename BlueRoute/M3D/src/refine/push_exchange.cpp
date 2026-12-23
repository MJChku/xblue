// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/construct/planning.hpp"
#include "routing/core/geometry.hpp"
#include "routing/parallel/leases.hpp"
#include "routing/refine/push.hpp"
#include "routing/search/cut.hpp"

namespace routing {

bool DirectedPush::smooth(int n,int gain,bool demand){
   ++epoch;++graphTries;sign=1;ax=&axes[axis];seed=demand?n:-1;focus=-1;partial=false;
   int x0=W-1,x1=0,y0=H-1,y1=0;
   if(demand){
     for(size_t i=1;i+1<old.size();i++)dropMark[old[i]]=epoch;
     for(int v:route){pathMark[v]=epoch;x0=min(x0,px[v]);x1=max(x1,px[v]);y0=min(y0,py[v]);y1=max(y1,py[v]);}
   }else{
     auto &e=a.trees[n]->edges;int v=e[w.rnd(e.size())].first;
     x0=x1=px[v];y0=y1=py[v];route.clear();
   }
   int margin=demand?2+w.rnd(3):3+w.rnd(8),span=1+w.rnd(4);
   if(demand){long pr=0;for(int v:route)pr+=ld[pz[v]]-ld[L/2];margin+=normExtra(pr);}
   x0=max(0,x0-margin);x1=min(W-1,x1+margin);y0=max(0,y0-margin);y1=min(H-1,y1+margin);
   graphGroups.clear();freeEdges.clear();int count=2;
   auto group=[&](int g){
     if(graphGroupTag[g]==epoch)return;
     graphGroupTag[g]=epoch;graphGroups.push_back(g);
     constraintsLo[g]=0;constraintsHi[g]=ax->size-1;
   };
   for(int z=0;z<L;z++)for(int y=y0;y<=y1;y++)for(int x=x0;x<=x1;x++){
     int v=x+W*y+z*WH,id=ax->edge[v];
     if(id<0 || (seed>=0 && a.owner[v]==seed))continue;
     auto &p=ax->port[id];int t=p.old;
     Domain d{max(0,t-span),min(ax->size-1,t+span),count};
     dom[id]=d;freeTag[id]=epoch;count+=d.hi-d.lo;
     freeEdges.push_back(id);group(p.group[0]);group(p.group[1]);
   }
   if(freeEdges.empty())return false;
   auto domain=[&](int id)->Domain{
     if(id>=0 && freeTag[id]==epoch)return dom[id];
     int t=id>=0?ax->port[id].old:-1-id;return {t,t,0};
   };
   auto variable=[](Domain d,int t){return t<=d.lo?0:t>d.hi?1:d.id+t-d.lo-1;};
   if(demand){
     for(int v:route){
       int t=coord(v,axis),base=v-t*ax->stride;
       if(t && pathMark[v-ax->stride]==epoch)continue;
       int end=t;
       while(end+1<ax->size && pathMark[base+(end+1)*ax->stride]==epoch)++end;
       for(int h=max(0,t-span);h<ax->size && h<=end+span;){
         int g=ax->site[base+h*ax->stride];
         if(g<0){++h;continue;}
         auto &b=ax->group[g];h=b.hi+1;
         if(b.net==seed)continue;
         if(graphGroupTag[g]!=epoch){if(b.lo<=end && b.hi>=t)return false;continue;}
         bool up=b.lo>end;
         if(b.hi>=t && b.lo<=end){
           int pushUp=end+1-b.lo,pushDown=b.hi-t+1;
           up=pushUp+w.rnd(3)<pushDown+w.rnd(3);
           if(end+1>=ax->size)up=false;if(t==0)up=true;
           for(int k=b.lo;k<=b.hi;k++)if(pin[b.base+k*ax->stride]>=0){
             if(k>=t && k<=end)return false;up=k>end;break;
           }
         }
         if(up)constraintsLo[g]=max(constraintsLo[g],end+1);
         else constraintsHi[g]=min(constraintsHi[g],t-1);
         if(constraintsLo[g]>constraintsHi[g])return false;
       }
     }
   }
   constexpr int inf=1000000;CutGraph cut(count);
   bool possible=true;
   auto link=[&](int u,int v,int cost){
     if(u==v || u==1 || v==0)return;
     if(u==0 && v==1){if(cost==inf)possible=false;return;}
     cut.edge(u,v,cost);
   };
   for(int id:freeEdges){
     Domain d=dom[id];auto &p=ax->port[id];
     for(int t=d.lo+1;t<=d.hi;t++){
       int var=variable(d,t);if(t>d.lo+1)link(var,var-1,inf);
       if(axis==2){
         int cost=(ld[t]-ld[t-1])*a.load[p.child];
         if(cost>0)link(var,1,cost);else if(cost<0)link(0,var,-cost);
       }
     }
   }
   auto eachPort=[&](const Group &b,auto fn){
     fn(b.input>=0?b.input:-1-coord(b.entry,axis));
     for(auto [id,wt]:b.ports)fn(id);
   };
   auto order=[&](int left,int right){
     eachPort(ax->group[left],[&](int i){
       auto u=domain(i);
       eachPort(ax->group[right],[&](int j){
         auto v=domain(j);int lo=max(u.lo,v.lo),hi=min(u.hi,v.hi);
         if(u.lo>v.hi-1){possible=false;return;}
         for(int t=lo;t<=hi;t++)link(variable(u,t),variable(v,t+1),inf);
       });
     });
   };
   for(int g:graphGroups){
     auto &b=ax->group[g];int in=b.input<0?-1-coord(b.entry,axis):b.input;
     auto u=domain(in);int unit=axis==2?via:ld[pz[b.entry]];
     for(auto [out,wt]:b.ports){
       auto v=domain(out);
       for(int t=min(u.lo,v.lo)+1;t<=max(u.hi,v.hi);t++){
         int left=variable(u,t),right=variable(v,t);link(left,right,wt*unit);link(right,left,wt*unit);
       }
     }
     if(demand && (constraintsLo[g] || constraintsHi[g]<ax->size-1)){
       eachPort(b,[&](int id){
         auto v=domain(id);link(0,variable(v,constraintsLo[g]),inf);link(variable(v,constraintsHi[g]+1),1,inf);
       });
     }
     for(int t=b.hi+1;t<ax->size && t<=b.hi+2*span;t++){
       int h=ax->site[b.base+t*ax->stride];if(h>=0){order(g,h);break;}
     }
     for(int t=b.lo-1;t>=0 && t>=b.lo-2*span;t--){
       int h=ax->site[b.base+t*ax->stride];if(h>=0){if(graphGroupTag[h]!=epoch)order(h,g);break;}
     }
     if(!possible)return false;
   }
   cut.solve();
   touched.clear();netsTouched.clear();ports.clear();
   for(int id:freeEdges){
     Domain d=dom[id];int at=d.lo;
     while(at<d.hi && cut.level[variable(d,at+1)]>=0)++at;
     auto &p=ax->port[id];if(at==p.old)continue;
     ports.push_back(id);portMark[id]=epoch;p.at=at;
     for(int g:p.group)touch(g,1);
   }
   if(touched.empty() && !demand)return false;
   int change=collateral()-gain;
   isCut=true;bool ok=change<0 && commit(change);isCut=false;if(ok)++graphWins;return ok;
 }

bool DirectedPush::candidate(int n,int gainLeft,int parentDir,vector<int> const &hits,int depth){
   if(hits.empty() || zWork<=0 || depth>64)return false;
   int top=hits[0],bot=top;
   for(int v:hits){if(!a.interior(v))return false;if(a.depth[v]<a.depth[top])top=v;if(a.depth[v]>a.depth[bot])bot=v;}
   vector<int> base;
   for(int v=bot;a.interior(v) && (int)base.size()<100;v=a.parent[v]){
     base.push_back(v);if(v==top)break;
   }
   if(base.empty() || base.back()!=top)return false;
   for(int v:hits)if(find(base.begin(),base.end(),v)==base.end())return false;
   reverse(base.begin(),base.end());
   // Opposing lands near the first bend give a parallel bundle room to move.
   struct Option {int cost,key,dir;vector<int> prev,path;};
   vector<Option> options;
   int stride[3]={1,W,WH};
   for(int pad=0;pad<3 && zWork>0;pad++){
     vector<int> span=base;
     int lead=1+(pad==0?0:pad==1?w.rnd(6):4+w.rnd(17));
     int tail=1+(pad==0?0:pad==1?w.rnd(6):4+w.rnd(17));
     for(int i=0;i<lead && a.interior(span.front());i++)span.insert(span.begin(),a.parent[span.front()]);
     for(int i=0;i<tail && a.interior(span.back());i++)span.push_back(a.kid[span.back()]);
     int first=span.front(),last=span.back(),weight=a.load[last];
     if((int)span.size()>96 || span.size()>max<size_t>(3,a.trees[n]->edges.size()*4/5))continue;
     for(size_t i=1;i+1<span.size();i++)zDrop[span[i]]=zGen;
     int was=a.depth[last]-a.depth[first],start=w.rnd(6);
     auto trial=[&](vector<int>&path,int dir){
       if(path.size()<2 || path.front()!=first || path.back()!=last)return;
       int cost=0,blocks=0,lastNet=-1;
       for(size_t i=1;i<path.size();i++){
         int v=path[i];cost+=delay(path[i-1],v);
         if(i+1==path.size())break;
         if(zClaim[v]==zGen || pin[v]>=0)return;
         int m=a.owner[v];
         if(m>=0 && zDrop[v]!=zGen){
           if(m==n || zBusy[m]==zGen || !a.interior(v))return;
           blocks+=m==lastNet?1:5;lastNet=m;
         }
       }
       cost=(cost-was)*weight;if(cost>=gainLeft+12)return;
       int key=cost*2+blocks*(2+w.rnd(4))+(dir!=parentDir)*3;
       if(options.size()>=6 && options.back().key<=key)return;
       for(auto &o:options)if(o.path==path)return;
       options.push_back({cost,key,dir,span,path});
       sort(options.begin(),options.end(),[](auto &a,auto &b){return a.key<b.key;});
       if(options.size()>6)options.pop_back();
     };
     for(int i=0;i<10;i++){
       int d=i==0 && parentDir>=0?parentDir:(i+start)%6,axid=d/2,sgn=(d&1)?1:-1;
       int k=i<6?1:2+w.rnd(4),dim=axid==0?W:axid==1?H:L;
       auto warp=[&](int v){int c=coord(v,axid);return v+(clamp(c+sgn*k,0,dim-1)-c)*stride[axid];};
       vector<int> path;++traceGen;appendPoint(path,first);stitch(path,warp(first),axid);
       for(int v:span)appendPoint(path,warp(v));
       stitch(path,last,axid);trial(path,d);
     }
     for(int r=0;r<5;r++){
       int z=r==0?pz[first]:r==1?pz[last]:w.rnd(L),end=(r<2 || w.rnd(2))?z:w.rnd(L),axis0=w.rnd(2);
       vector<int> path;++traceGen;appendPoint(path,first);stitch(path,first%WH+WH*z,2);
       stitch(path,last,axis0);stitch(path,end*WH,2);stitch(path,last,1-axis0);stitch(path,last,2);
       trial(path,-1);
     }
     for(size_t i=1;i+1<span.size();i++)zDrop[span[i]]=0;
   }
   for(auto &o:options){
     if(zWork--<=0)return false;
     ++zipSteps;int len=patches.size();
     patches.push_back({n,o.prev,o.path});place(patches.back(),zGen);
     if(closeZipper(gainLeft-o.cost,o.dir,depth+1))return true;
     while((int)patches.size()>len){place(patches.back(),0);patches.pop_back();}
   }
   return false;
 }

bool DirectedPush::closeZipper(int gainLeft,int dir,int depth){
   if(gainLeft<=-12)return false;
   int net=-1;vector<int> hits;
   for(auto &p:patches)for(size_t i=1;i+1<p.path.size();i++){
     int v=p.path[i],m=a.owner[v];if(m<0 || m==p.n || zDrop[v]==zGen)continue;
     if(zBusy[m]==zGen)return false;
     if(net<0)net=m;if(net==m)hits.push_back(v);
   }
   if(net<0){zDepth=depth;return gainLeft>0;}
   return candidate(net,gainLeft,dir,hits,depth);
 }

bool DirectedPush::zipper(int gain){
   ++zipCalls;++zGen;patches.clear();
   patches.push_back({seed,old,route});place(patches[0],zGen);
   int startScore=a.score;zWork=40;
   if(!closeZipper(gain,-1,0))return false;
   // The overlay forbids overlaps between all patch interiors. Fixed endpoints
   // and every unchanged branch of every donor stayed in place throughout.
   vector<Edges> edits;
   for(auto &p:patches){
     Edges e;for(auto [v,up]:a.trees[p.n]->edges){
       if(v==p.old.back()){
         for(size_t i=1;i<p.path.size();i++)e.emplace_back(p.path[i],p.path[i-1]);
       }else if(zDrop[v]!=zGen)e.emplace_back(v,up);
     }
     edits.push_back(move(e));w.save(p.n);
   }
   for(auto &p:patches)a.remove(p.n);
   for(size_t i=0;i<edits.size();i++)w.replace(patches[i].n,move(edits[i]));
   if(a.score>=startScore){w.rollback();return false;}
   w.forget();refresh();++zipWins;
   if(patches.size()>1){
     ++stats.acceptedBundles;stats.acceptedDepth+=zDepth;stats.acceptedWidth+=patches.size()-1;
   }
   return true;
 }

DirectedPush::Bid DirectedPush::makeBid(){
   auto previous=a.trees[seed];int n=seed;
   ++bidEpoch;
   for(size_t i=1;i+1<old.size();i++)bidTag[old[i]]=bidEpoch;
   int stub=old.front();
   while(stub!=loV && a.interior(stub)){bidTag[stub]=bidEpoch;stub=a.parent[stub];}
   Edges e;
   for(auto [v,p]:previous->edges){
     if(v==hiV){for(size_t i=1;i<route.size();i++)e.emplace_back(route[i],route[i-1]);}
     else if(bidTag[v]!=bidEpoch)e.emplace_back(v,p);
   }
   ++bidEpoch;
   for(auto [v,p]:e){
     if(bidTag[v]==bidEpoch)return {n,previous,{}};
     bidTag[v]=bidEpoch;bidParent[v]=p;
   }
   auto dest=make_shared<Tree>();dest->edges.emplace_back(nets[n].root,-1);bidDepth[nets[n].root]=0;
   for(size_t i=0;i<dest->edges.size();i++){
     int v=dest->edges[i].first;if(terminal[v]==n)dest->score+=bidDepth[v];
     for(int u:adj[v])if(u>=0 && bidTag[u]==bidEpoch && bidParent[u]==v){
       dest->edges.emplace_back(u,v);bidDepth[u]=bidDepth[v]+delay(v,u);dest->space+=spaceCost(v,u);
     }
   }
   if(dest->edges.size()!=e.size() || dest->score>=previous->score)return {n,previous,{}};
   return {n,previous,dest};
 }

void DirectedPush::exchange(Bid bid){
   if(!bid.next || bid.oldTree==bid.next || bid.oldTree->score<=bid.next->score)return;
   vector<int> blocks;
   for(auto [v,p]:bid.next->edges){int m=a.owner[v];if(m>=0 && m!=bid.n)blocks.push_back(m);}
   int key=blocks.empty()?bid.n:blocks[w.rnd(blocks.size())];
   vector<Bid> buyers{bid};
   auto &book=offers[key];
   if(!book.empty()){
     int start=w.rnd(book.size());
     for(size_t i=0;i<book.size() && buyers.size()<4;i++){
       auto &other=book[(start+i)%book.size()];if(other.n==bid.n || other.oldTree!=a.trees[other.n])continue;
       buyers.push_back(other);if(!legalTogether(buyers))buyers.pop_back();
       if(buyers.size()>1 && !w.rnd(3))break;
     }
   }
   if(!blocks.empty()){
     if(book.size()<16)book.push_back(bid);else book[w.rnd(book.size())]=bid;
   }
   if(!legalTogether(buyers))return;
   ++groupPushTry;int before=a.score,credit=0;
   vector<int> demandSites;
   // Keep only the cells not already held by a buyer on the work queue.
   // All final buyer cells, including retained junctions, are reserved.
   for(auto &b:buyers){
     credit+=b.oldTree->score-b.next->score;
     for(auto [v,p]:b.next->edges)if(a.owner[v]>=0 && netBid[a.owner[v]]!=market)demandSites.push_back(v);
   }
   if(demandSites.size()>320)return;
   for(auto &b:buyers)a.remove(b.n);
   refresh();route.swap(demandSites);
   int initial=a.score,stepsUsed=0,maxDepth=0;
   pressureAuction=true;partial=true;seed=-1;bool packed=false;
   for(int stage=0;stage<32;stage++){
     focus=-1;int weight=0;
     for(int v:route)if(a.owner[v]>=0 && !w.rnd(++weight))focus=a.owner[v];
     if(focus<0){packed=true;break;}
     if(stage==0 && w.rnd(2))focus=-1;
     array<pair<int,int>,6> opt;
     for(int d=0;d<6;d++){
       axis=d/2;sign=(d&1)?1:-1;ax=&axes[axis];++epoch;
       ++stats.attempts;opt[d]={100000000,d};
       if(solve()){
         int delta=collateral();
         if(a.score-initial+delta<credit+8)opt[d].first=delta+w.rnd(3);
       }
     }
     sort(opt.begin(),opt.end());bool success=false;
     for(auto [c,d]:opt){
       if(c==100000000)break;
       axis=d/2;sign=(d&1)?1:-1;ax=&axes[axis];++epoch;
       ++stats.attempts;
       if(!solve() || !commit(collateral()))continue;
       stepsUsed+=ports.size();for(int g:touched)maxDepth=max(maxDepth,level[g]);success=true;break;
     }
     if(!success && focus>=0)break;
   }
   int gain=credit+initial-a.score;
   if(packed && gain>0){
     for(auto &b:buyers)for(auto [v,p]:b.next->edges)if(a.owner[v]>=0)packed=false;
   }
   if(packed && gain>0){
     for(auto &b:buyers)a.put(b.n,b.next);refresh();
     ++groupPushWin;groupBuyers+=buyers.size();groupGain+=gain;++stats.wins;
     if(stepsUsed){++stats.acceptedBundles;stats.acceptedSteps+=stepsUsed;stats.acceptedWidth+=savedNets.size();stats.acceptedDepth+=maxDepth;}
     for(int n:savedNets)saved[n].reset();savedNets.clear();
   }else{
     restoreMixed();for(auto &b:buyers)a.put(b.n,b.oldTree);refresh();
   }
   partial=false;pressureAuction=false;focus=-1;route.swap(demandSites);
 }

Ptr DirectedPush::elastic(int n,int axisId,const vector<int>&hits,int price,int reach){
   constexpr int inf=3000000;
   auto &x=axes[axisId];int r=1+w.rnd(axisId==2?5:6);
   int x0=W,x1=-1,y0=H,y1=-1,z0=L,z1=-1;
   for(int v:hits){
     x0=min(x0,px[v]);x1=max(x1,px[v]);y0=min(y0,py[v]);y1=max(y1,py[v]);z0=min(z0,pz[v]);z1=max(z1,pz[v]);
   }
   auto &gs=x.netGroups[n];
   for(int id:x.netPorts[n]){
     auto &p=x.port[id];int v=p.child,t=p.old;
     bool local=hits.empty() || (px[v]>=x0-reach && px[v]<=x1+reach && py[v]>=y0-reach && py[v]<=y1+reach &&
           pz[v]>=z0-2 && pz[v]<=z1+2);
     wLo[id]=local?max(0,t-r):t;wHi[id]=local?min(x.size-1,t+r):t;
   }
   for(auto it=gs.rbegin();it!=gs.rend();++it){
     auto &g=x.group[*it];int in=g.input,t0=coord(g.entry,axisId);
     int lo=in<0?t0:wLo[in],hi=in<0?t0:wHi[in],a0=lo,b0=hi;
     for(auto [id,wgt]:g.ports){a0=min(a0,id<0?-1-id:wLo[id]);b0=max(b0,id<0?-1-id:wHi[id]);}
     rowCost[a0]=0;
     for(int t=a0;t<=b0;t++){
       int v=g.base+t*x.stride,m=a.owner[v],c=0;
       if((pin[v]>=0 && pin[v]!=n) || wClaim[v]==waveGen)c=inf;
       else if(m>=0 && m!=n && wMoved[m]!=waveGen)c=price>=inf?inf:price*(1+min(2,a.load[v]-1))+(a.child[v]>1?4:0);
       rowCost[t+1]=rowCost[t]+c;
     }
     auto toll=[&](int l,int h){return rowCost[h+1]-rowCost[l];};
     int unit=axisId==2?via:ld[pz[g.entry]];
     for(int t=lo;t<=hi;t++){
       int cost=toll(t,t),idx=t-lo;
       for(auto [id,wgt]:g.ports){
         if(cost>=inf)break;
         if(id<0){
           int k=-1-id;cost+=unit*4*abs(k-t)*wgt+toll(min(k,t),max(k,t))-toll(t,t);continue;
         }
         auto &p=x.port[id];int step=axisId==2?0:delay(p.child,a.parent[p.child]);
         int best=inf,at=wLo[id];
         for(int k=wLo[id];k<=wHi[id];k++){
           int branch=wCosts[id][k-wLo[id]];
           if(branch>=best)continue;
           int d=4*wgt*(unit*abs(k-t)+(axisId==2?ld[k]:step));
           int fee=toll(min(k,t),max(k,t))-toll(t,t);
           int val=branch+d+fee;
           if(val<best){best=val;at=k;}
         }
         cost+=best;wChoice[id][idx]=at-wLo[id];
       }
       if(in>=0)wCosts[in][idx]=min(inf,cost);else if(cost>=inf)return {};
     }
   }
   ++bidEpoch;auto tree=make_shared<Tree>();
   auto emit=[&](int v,int p){
     if(bidTag[v]==bidEpoch || (p>=0 && bidTag[p]!=bidEpoch))return false;
     bidTag[v]=bidEpoch;tree->edges.emplace_back(v,p);
     bidDepth[v]=p<0?0:bidDepth[p]+delay(v,p);
     if(terminal[v]==n)tree->score+=bidDepth[v];
     if(p>=0)tree->space+=spaceCost(v,p);
     return true;
   };
   for(int h:gs){
     auto &g=x.group[h];int id=g.input,t=id<0?coord(g.entry,axisId):wAt[id],j=id<0?0:t-wLo[id];
     int lo=t,hi=t;
     for(auto [port,wt]:g.ports){
       int k=port<0?-1-port:(wAt[port]=wLo[port]+wChoice[port][j]);lo=min(lo,k);hi=max(hi,k);
     }
     int v=g.base+t*x.stride;
     if(!emit(v,id<0?-1:g.up+(t-coord(g.entry,axisId))*x.stride))return {};
     for(int k=t;k>lo;k--)if(!emit(g.base+(k-1)*x.stride,g.base+k*x.stride))return {};
     for(int k=t;k<hi;k++)if(!emit(g.base+(k+1)*x.stride,g.base+k*x.stride))return {};
   }
   return tree;
 }

} // namespace routing
