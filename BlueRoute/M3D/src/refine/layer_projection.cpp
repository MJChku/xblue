// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/refine/move.hpp"
#include "routing/config/config.hpp"
#include "routing/core/geometry.hpp"
#include "routing/core/math.hpp"
#include "routing/core/verify.hpp"
#include "routing/parallel/incumbent.hpp"
#include "routing/parallel/leases.hpp"
#include "routing/parallel/team.hpp"
#include "routing/parallel/worker.hpp"
#include "routing/refine/anneal.hpp"
#include "routing/refine/layer_projection.hpp"
#include "routing/refine/weave.hpp"
#include "routing/schedule/clock.hpp"
#include "routing/search/cut.hpp"

namespace routing {

pair<int,int> FixedProjection::eval(int i)const{
   const auto &a=g[i];int in=z[i],bits=a.pins|(1<<in);
   int d=a.par<0?0:a.weight*ld[in];
   for(int e:a.children){bits|=1<<z[e];d+=via*g[e].weight*abs(z[e]-in);}
   for(int t=a.pins;t;t&=t-1)d+=via*abs(__builtin_ctz(t)-in);
   int lo=__builtin_ctz(bits),hi=31-__builtin_clz(bits);
   return {((2<<hi)-1)^((1<<lo)-1),d};
 }

bool FixedProjection::finish(double heat){
   if(changed.empty())return false;
   int delta=0;
   for(int i:touched){auto [bits,cost]=eval(i);trialMask[i]=bits;delta+=cost-nodeCost[i];}
   for(int i:touched)for(int j:columns[g[i].xy])if(j!=i && (trialMask[i]&(mark[j]==stamp?trialMask[j]:mask[j]))){undo();return false;}
   if(delta>0 && (heat<=0 || generate_canonical<double,32>(w.rng)>=routeExp(-delta/heat))){undo();return false;}
   for(int i:touched){mask[i]=trialMask[i];nodeCost[i]=eval(i).second;}
   bool multi=false;for(int e:changed)multi|=g[e].net!=g[changed[0]].net;
   coupled+=multi;++accepts;up+=delta>0;score+=delta;return true;
 }

void FixedProjection::fast(double heat){
   ++tries;begin();int e=ports[w.rnd(ports.size())],from=z[e];
   int dest=w.rnd(L);if(dest==from)dest=(from+1+w.rnd(L-1))%L;
   int len=w.rnd(4)?1+w.rnd(16):64;
   moveRun(e,dest,w.rnd(len),w.rnd(len));
   int mode=w.rnd(4);
   if(mode){
     // Move obstructing strands together. A swap maps to the old track;
     // a push moves the next strand in the same direction as the first.
     for(size_t k=0;k<touched.size() && touched.size()<96;k++){
       int i=touched[k];int bits=eval(i).first;
       for(int j:columns[g[i].xy])if(j!=i && mark[j]!=stamp && (mask[j]&bits)){
         int destination=mode==1?from:clamp(z[j]+(dest>from?1:-1),0,L-1);
         if(mode==3)destination=dest>from?31-__builtin_clz(bits)+1:__builtin_ctz(bits)-1;
         if(destination<0 || destination>=L)continue;
         auto shift=[&](int p){if(p>=0 && z[p]!=destination && ((1<<z[p])&bits))moveRun(p,destination,1+w.rnd(len),1+w.rnd(len));};
         if(g[j].par>=0)shift(j);for(int p:g[j].children)shift(p);
       }
     }
   }
   finish(heat);
 }

int FixedProjection::proposalCost(int e,int layer)const{
   int cost=8*g[e].weight*ld[layer];
   if(!field)return cost;
   int xy=g[e].xy,parent=g[g[e].par].xy;
   int x=px[xy],y=py[xy],r=max(abs(x-fx),abs(y-fy));
   if(r>=fr)return cost;
   int local=field*(fr-r)/fr;
   bool isX=py[parent]==y;
   if(layer==2 || layer==3){
     bool reverse=pattern==1?(x<fx):(pattern==2?(y<fy):pattern==3);
     bool desired=isX==(layer==2);if(reverse)desired=!desired;
     if(!desired)cost+=local;
   }else if(layer==0 || layer==L-1)cost+=local*2;
   return cost;
 }

void FixedProjection::orderCut(bool whole,double heat){
   ++cutTries;++tries;
   int lead=ports[w.rnd(ports.size())],cell=g[lead].xy;
   int span=gridLength(3+w.rnd(9)),x0=max(0,px[cell]-w.rnd(span)),y0=max(0,py[cell]-w.rnd(span));
   int x1=min(W-1,x0+span),y1=min(H-1,y0+span);
   if(whole){x0=y0=0;x1=W-1;y1=H-1;}
   if(id.empty()){id.resize(g.size());lo.resize(g.size());hi.resize(g.size());edgeTag.resize(g.size());}
   ++window;
   vector<int> active,sites;vector<vector<int>> order;
   for(int y=y0;y<=y1;y++)for(int x=x0;x<=x1;x++){
     int c=y*W+x;if(columns[c].empty())continue;sites.push_back(c);order.push_back(columns[c]);auto &v=order.back();
     sort(v.begin(),v.end(),[&](int a,int b){return mask[a]<mask[b];});
     for(int e:v)if(g[e].par>=0){
       int p=g[g[e].par].xy;
       if(px[p]>=x0 && px[p]<=x1 && py[p]>=y0 && py[p]<=y1){active.push_back(e);edgeTag[e]=window;lo[e]=0;hi[e]=L-1;}
     }
   }
   if(active.empty())return;
   if(!whole){
     // Reverse a pair's order along a shared stretch, or move a run across
     // several tracks. All other port heights inside the box may respond.
     auto &stack=columns[cell];
     if(stack.size()>1){
       int b=stack[w.rnd(stack.size())],a=lead;
       if(a==b){for(int j:stack)if(j!=a){b=j;break;}}
       int n=g[a].net,m=g[b].net,side=w.rnd(2)?1:-1,mode=w.rnd(5);
       for(size_t k=0;k<order.size();k++){
         auto &v=order[k];int ia=-1,ib=-1;
         for(int t=0;t<(int)v.size();t++){if(g[v[t]].net==n)ia=t;if(g[v[t]].net==m)ib=t;}
         if(ia>=0 && ib>=0 && ia!=ib && mode!=0)swap(v[ia],v[ib]);
         else if(mode==0 && ia>=0 && ia+side>=0 && ia+side<(int)v.size())swap(v[ia],v[ia+side]);
       }
     }
   }
   auto each=[&](int i,auto f){
     if(g[i].par>=0)f(i);else f(-1-z[i]);
     for(int e:g[i].children)f(e);
     for(int t=g[i].pins;t;t&=t-1)f(-1-__builtin_ctz(t));
   };
   auto isVar=[&](int e){return e>=0 && edgeTag[e]==window;};
   auto fixed=[&](int e){return e<0?-1-e:z[e];};
   // Propagate bounds first. Most ports in the dense centre end up
   // fixed or binary. Infeasible changes of order fail here cheaply.
   bool progress=true;
   while(progress){
     progress=false;
     for(auto &v:order)for(int dir:{1,-1}){
       int limit=dir==1?0:L-1;
       for(int t=dir==1?0:(int)v.size()-1;t>=0 && t<(int)v.size();t+=dir){
         bool ok=true;int ext=limit;
         each(v[t],[&](int e){
           int h=fixed(e);
           if(isVar(e)){
             if(dir==1 && lo[e]<limit){lo[e]=limit;progress=true;}
             if(dir<0 && hi[e]>limit){hi[e]=limit;progress=true;}
             h=dir==1?lo[e]:hi[e];if(lo[e]>hi[e])ok=false;
           }else if((h-limit)*dir<0)ok=false;
           ext=dir>0?max(ext,h):min(ext,h);
         });
         if(!ok)return;limit=ext+dir;
       }
     }
   }
   int nodes=2;for(int e:active){id[e]=nodes;nodes+=hi[e]-lo[e];}
   CutGraph cut(nodes);
   auto threshold=[&](int e,int k){if(!isVar(e))return fixed(e)>=k?0:1;return k<=lo[e]?0:k>hi[e]?1:id[e]+k-lo[e]-1;};
   constexpr int inf=100000000;
   auto arc=[&](int a,int b,int cost){if(a!=b && a!=1 && b!=0 && !(a==0 && b==1))cut.edge(a,b,cost);};
   for(int e:active){
     for(int k=lo[e]+1;k<=hi[e];k++){
       int t=threshold(e,k),diff=proposalCost(e,k)-proposalCost(e,k-1);
       if(diff>0)arc(t,1,diff);if(diff<0)arc(0,t,-diff);
       arc(t,threshold(e,k-1),inf);
     }
   }
   for(const auto &v:order)for(size_t t=0;t<v.size();t++){
     int i=v[t],p=g[i].par<0?-1-z[i]:i;
     auto viaCost=[&](int e,int weight){
       for(int k=1;k<L;k++){int a=threshold(p,k),b=threshold(e,k);arc(a,b,(8*via+extraVia)*weight);arc(b,a,(8*via+extraVia)*weight);}
     };
     for(int e:g[i].children)viaCost(e,g[e].weight);
     for(int b=g[i].pins;b;b&=b-1)viaCost(-1-__builtin_ctz(b),1);
     if(t+1<v.size())each(i,[&](int e){each(v[t+1],[&](int f){
       for(int k=0;k<L;k++)arc(threshold(e,k),threshold(f,k+1),inf);
     });});
   }
   cut.solve();begin();
   for(int e:active){
     int h=lo[e];while(h<hi[e] && cut.level[threshold(e,h+1)]>=0)++h;
     change(e,h);
   }
   ++cutFit;int before=score;
   if(finish(heat) && score<before)++cutWin;
 }

bool FixedProjection::fitTree(int n,int penalty){
   constexpr int inf=1000000;
   for(int i=startNet[n+1]-1;i>=startNet[n];i--){
     int occupied=0,solid=0;
     for(int j:columns[g[i].xy])if(j!=i){
       solid|=g[j].pins;if(g[j].par<0)solid|=1<<z[j];
       if(g[j].net==n || held[g[j].net]!=draft)
         occupied|=mark[j]==stamp?eval(j).first:mask[j];
     }
     if(!penalty)solid|=occupied;
     int branchPins=g[i].pins;
     for(int in=0;in<L;in++){
       int bit=1<<in;int pinned=branchPins|bit;
       int range=(2<<(31-__builtin_clz(pinned)))-(1<<__builtin_ctz(pinned));
       if((solid&range) || (g[i].par<0 && z[i]!=in)){dp[i][in]=inf;continue;}
       int cost=(g[i].par<0?0:g[i].weight*ld[in])+penalty*__builtin_popcount((unsigned)(range&occupied));
       for(int t=branchPins;t;t&=t-1)cost+=via*abs(in-__builtin_ctz(t));
       for(int e:g[i].children){
         int best=inf,choice=z[e];
         for(int h=0;h<L;h++){
           int path=(2<<max(h,in))-(1<<min(h,in));
           if(path&solid)continue;
           int v=dp[e][h]+g[e].weight*via*abs(h-in)+penalty*__builtin_popcount((unsigned)(occupied&path));
           if(v<best || (v==best && h==z[e])){best=v;choice=h;}
         }
         take[e][in]=choice;cost+=best;
       }
       dp[i][in]=min(inf,cost);
     }
   }
   int root=startNet[n];
   if(dp[root][z[root]]>=inf)return false;
   for(int i=root+1;i<startNet[n+1];i++)change(i,take[i][z[g[i].par]]);
   return true;
 }

void FixedProjection::treeGroup(double heat){
   ++tries;++groupCalls;
   if(L>8)return;
   if(startNet.empty()){
     startNet.resize(N+1);held.resize(N);dp.resize(g.size());take.resize(g.size());
     startNet[N]=g.size();for(int i=0;i<(int)g.size();i++)if(g[i].par<0)startNet[g[i].net]=i;
   }
   ++draft;begin();
   int lead=w.rnd(N),fee=w.rnd(4)?1+w.rnd(6):0;
   if(!fitTree(lead,fee) || changed.empty()){undo();return;}
   orderNet.clear();
   for(int i:touched)for(int j:columns[g[i].xy])if(g[j].net!=lead && (eval(i).first&mask[j])){
     int n=g[j].net;if(held[n]!=draft){orderNet.push_back(n);held[n]=draft;}
   }
   if(orderNet.size()>10){undo();return;}
   shuffle(orderNet.begin(),orderNet.end(),w.rng);
   for(int n:orderNet){
     if(!fitTree(n,0)){undo();return;}
     held[n]=0;
   }
   int before=score;
   if(finish(heat)){++groupFit;groupGain+=before-score;}
 }

shared_ptr<FixedProjection::LayerTree> FixedProjection::conditional(int n,const vector<Ban>&bans){
   const int l=startNet[n],r=startNet[n+1],inf=1000000;
   fill(banBits.begin()+l,banBits.begin()+r,0);
   for(auto b:bans)if(b.i>=l && b.i<r)banBits[b.i]|=1<<b.level;
   for(int i=r-1;i>=l;i--){
     int solid=wallBits[i]|banBits[i],pins=g[i].pins;
     for(int h=0;h<L;h++){
       int span=pins|(1<<h);
       int bounds=(2<<(31-__builtin_clz(span)))-(1<<__builtin_ctz(span));
       if((solid&bounds) || (g[i].par<0 && h!=z[i])){dp[i][h]=inf;continue;}
       int c=g[i].par<0?0:g[i].weight*ld[h];
       for(int b=pins;b;b&=b-1)c+=via*abs(h-__builtin_ctz(b));
       dp[i][h]=c;
     }
     for(int e:g[i].children){
       array<int,8> cost;array<unsigned char,8> choice;
       int step=via*g[e].weight;
       for(int k=0;k<L;k++){cost[k]=solid&(1<<k)?inf:dp[e][k];choice[k]=k;}
       for(int k=1;k<L;k++)if(!(solid&(1<<k)) && cost[k-1]+step<cost[k]){
         cost[k]=cost[k-1]+step;choice[k]=choice[k-1];}
       for(int k=L-2;k>=0;k--)if(!(solid&(1<<k)) && cost[k+1]+step<cost[k]){
         cost[k]=cost[k+1]+step;choice[k]=choice[k+1];}
       for(int h=0;h<L;h++){dp[i][h]=min(inf,dp[i][h]+cost[h]);take[e][h]=choice[h];}
     }
   }
   if(dp[l][z[l]]>=inf)return {};
   auto tree=make_shared<LayerTree>();tree->height.resize(r-l);tree->bits.resize(r-l);tree->value=dp[l][z[l]];
   tree->height[0]=z[l];
   for(int i=l;i<r;i++){
     int in=tree->height[i-l],b=(1<<in)|g[i].pins;
     for(int e:g[i].children){int h=take[e][in];tree->height[e-l]=h;b|=1<<h;}
     tree->bits[i-l]=(2<<(31-__builtin_clz(b)))-(1<<__builtin_ctz(b));
   }return tree;
 }

void FixedProjection::jointSearch(double heat){
   if(L>8)return;
   ++tries;++searchCalls;
   if(startNet.empty()){
     startNet.resize(N+1);held.resize(N);dp.resize(g.size());take.resize(g.size());
     startNet[N]=g.size();for(int i=0;i<(int)g.size();i++)if(g[i].par<0)startNet[g[i].net]=i;
   }
   if(wallBits.empty()){wallBits.resize(g.size());banBits.resize(g.size());idxNet.resize(N);slotOwner.resize(V);slotTime.resize(V);}
   ++draft;begin();int lead=w.rnd(N);
   vector<int> ids{lead};held[lead]=draft;
   if(fitTree(lead,1+w.rnd(5)))for(int i:touched)for(int j:columns[g[i].xy]){
     int n=g[j].net;if(held[n]!=draft && (eval(i).first&mask[j])){held[n]=draft;ids.push_back(n);}
   }
   undo();if(ids.size()>6)return;
   int extra=w.rnd(4);
   for(int k=0;k<5*(1+extra) && ids.size()<size_t(2+extra);k++){
     int n=ids[w.rnd(ids.size())],i=startNet[n]+w.rnd(startNet[n+1]-startNet[n]);
     const auto &col=columns[g[i].xy];int m=g[col[w.rnd(col.size())]].net;
     if(held[m]!=draft){held[m]=draft;ids.push_back(m);}
   }
   begin();int old=0;
   SearchState root;
   for(int n:ids){
     for(int i=startNet[n];i<startNet[n+1];i++){
       int occupied=0;
       for(int j:columns[g[i].xy])if(held[g[j].net]!=draft)occupied|=mask[j];
       wallBits[i]=occupied;old+=nodeCost[i];
     }
     idxNet[n]=root.paths.size();auto t=conditional(n,{});if(!t)return;
     root.paths.push_back(t);root.value+=t->value;
   }
   int limit=old+(heat>0?w.rnd(1+int(heat)):0);
   if(root.value>limit)return;
   vector<SearchState> queue;queue.push_back(move(root));++searchRoots;
   for(int it=0;it<searchLimit && !queue.empty();it++){
     int best=0;for(int j=1;j<(int)queue.size();j++)if(queue[j].value<queue[best].value)best=j;
     SearchState cur=move(queue[best]);if(best!=(int)queue.size()-1)queue[best]=move(queue.back());queue.pop_back();
     ++slotEpoch;++searchNodes;int u=-1,v=-1,h=-1,conflicts=0;
     for(int n:ids){
       int l=startNet[n];auto &route=*cur.paths[idxNet[n]];
       for(size_t j=0;j<route.bits.size();j++)for(int b=route.bits[j];b;b&=b-1){
         int k=__builtin_ctz(b),i=l+j,site=g[i].xy+k*WH;
         if(slotTime[site]==slotEpoch){
           if(!w.rnd(++conflicts)){u=i;v=slotOwner[site];h=k;}
         }else{slotOwner[site]=i;slotTime[site]=slotEpoch;}
       }
     }
     if(u<0){
       begin();for(int n:ids){
         int l=startNet[n];auto &path=cur.paths[idxNet[n]]->height;
         for(size_t j=1;j<path.size();j++)change(l+j,path[j]);
       }
       int before=score;if(finish(heat) && score<before){++searchImproved;searchSaved+=before-score;}
       return;
     }
     for(int i:{u,v}){
       int n=g[i].net,j=idxNet[n];
       SearchState child=cur;child.bans.push_back({i,h});
       auto t=conditional(n,child.bans);if(!t)continue;
       child.value+=t->value-child.paths[j]->value;
       if(child.value>limit)continue;
       child.paths[j]=move(t);queue.push_back(move(child));
     }
   }
 }

void FixedProjection::makeBids(){
   if(L>8)return;
   if(startNet.empty()){
     startNet.resize(N+1);held.resize(N);dp.resize(g.size());take.resize(g.size());
     startNet[N]=g.size();for(int i=0;i<(int)g.size();i++)if(g[i].par<0)startNet[g[i].net]=i;
   }
   w.bids.clear();vector<int> order(N);iota(order.begin(),order.end(),0);shuffle(order.begin(),order.end(),w.rng);
   vector<int> seen(V,-1),other(N,-1);int serial=0;
   for(int n:order){
     ++draft;++serial;begin();
     if(!fitTree(n,1+w.rnd(7)) || changed.empty()){undo();continue;}
     int predicted=0,blocked=0,nOwners=0;bool ok=true;
     auto t=make_shared<Tree>();
     for(int i=startNet[n];i<startNet[n+1];i++){
       auto &a=g[i];int xy=a.xy,h=z[i];auto [bits,c]=eval(i);predicted+=c;
       auto emit=[&](int v,int p){
         if(seen[v]==serial || (pin[v]>=0 && pin[v]!=n)){ok=false;return;}
         seen[v]=serial;t->edges.emplace_back(v,p);if(p>=0)t->space+=spaceCost(v,p);
         int m=w.a.owner[v];if(m>=0 && m!=n){++blocked;if(other[m]!=serial){++nOwners;other[m]=serial;}}
       };
       emit(xy+h*WH,a.par<0?-1:g[a.par].xy+h*WH);
       for(int j=h-1;j>=0 && (bits&(1<<j));j--)emit(xy+j*WH,xy+(j+1)*WH);
       for(int j=h+1;j<L && (bits&(1<<j));j++)emit(xy+j*WH,xy+(j-1)*WH);
     }
     undo();t->score=predicted;
     int cut=w.a.trees[n]->score-predicted;
     if(ok && cut>0 && nOwners<=8 && blocked<=36)w.bids.push_back({n,cut*8/(2+nOwners+blocked/4),move(t)});
   }
   stable_sort(w.bids.begin(),w.bids.end(),[](const auto &a,const auto &b){return a.gain>b.gain;});
 }

bool FixedProjection::install(){
   const int before=w.a.score;
   vector<int> modified(N);for(int e:ports)if(z[e]!=original[e])modified[g[e].net]=1;
   vector<Edges> edges(N);
   for(int i=0;i<(int)g.size();i++){
     auto &a=g[i];if(!modified[a.net])continue;
     int xy=a.xy,h=z[i],bits=eval(i).first;auto &out=edges[a.net];
     out.emplace_back(xy+h*WH,a.par<0?-1:g[a.par].xy+h*WH);
     for(int k=h-1;k>=0 && (bits&(1<<k));k--)out.emplace_back(xy+k*WH,xy+(k+1)*WH);
     for(int k=h+1;k<L && (bits&(1<<k));k++)out.emplace_back(xy+k*WH,xy+(k-1)*WH);
   }
   w.forget();for(int n=0;n<N;n++)if(modified[n]){w.save(n);w.a.remove(n);}
   for(int n=0;n<N;n++)if(modified[n])w.replace(n,move(edges[n]));
   MoveTrial trial(w,before,true);
   if(trial.delta()!=score-before || !checkedRoute(w.a)){trial.reject();return false;}
   trial.apply();return true;
 }

LayerMetrics profile(const vector<Ptr>&trees){
 LayerMetrics m{};for(int n=0;n<N;n++){const auto &e=trees[n]->edges;
   unordered_map<int,int> depth;
   for(auto [v,p]:e){int z=pz[v];m[2]+=z==0 || z==L-1;
     int d=p<0?0:depth[p]+(z!=pz[p]);depth[v]=d;if(terminal[v]==n)m[3]+=d;
     if(p>=0 && z==pz[p]){m[0]+=z==2 && px[p]!=px[v];m[1]+=z==3 && py[p]!=py[v];}
   }
 }return m;
}

void layerPhase(Worker &w,double stop,int cycle){
 vector<Ptr> champion;
 {champion=incumbent.trees;}
 w.forget();restoreTrees(w.a,champion);auto startTrees=w.a.trees;
 FixedProjection p(w);
 if(L>15 || p.ports.empty() || p.score!=w.a.score)return;
 double start=seconds();int fail=0;
 if(config.FULLCUT)p.orderCut(true,0);
 int best=p.score;vector<int> winner=p.z;double nextMix=seconds()+.085;
 int heat=config.LAYERHEAT;double scale=(.4+.12*(omp_get_thread_num()%10))*heat;
 const int cbsRate=config.LAYERSEARCH;
 const int groupRate=config.LAYERGROUP;
 const int cutRate=config.ORDCUT;
 for(int j=0;seconds()<stop-.025;j++){
   double f=(seconds()-start)/max(.001,stop-start);
   double temp=f>.7?0:scale*(1-f/.7)*(1-f/.7);
   if(cbsRate>0 && !w.rnd(cbsRate))p.jointSearch(temp);
   else if(groupRate>0 && !w.rnd(groupRate))p.treeGroup(temp);
   else if(cutRate>0 && !w.rnd(cutRate))p.orderCut(false,temp);
   else for(int i=0;i<48;i++)p.fast(temp);
   if(p.score<=best){best=p.score;winner=p.z;}
   if(seconds()>nextMix){
     if(p.install()){
       lock_guard guard(team->lock);mixLocked(w.a.trees);team->verified.save(*team->best,true);
     }else ++fail;
     restoreTrees(w.a,startTrees);nextMix=seconds()+.085;
   }
 }
 if(omp_get_thread_num()%4==0 || cycle>=config.LAYERROUNDS){
   p.z=move(winner);p.score=best;
 }
 if(cycle<config.LAYERROUNDS && config.LAYERTILT>0 && omp_get_thread_num()%4!=0){
   for(int i=0;i<(int)p.g.size();i++){auto a=p.eval(i);p.mask[i]=a.first;p.nodeCost[i]=a.second;}
   p.excite(40+w.rnd(140));
 }
 if(p.install()){
   if(cycle<config.LAYERROUNDS)p.makeBids();
   lock_guard guard(team->lock);mixLocked(w.a.trees);team->verified.save(*team->best,true);
 }else ++fail;
 #pragma omp critical(layer_report)
 {auto &s=layerCounters->layerStats;s.tries+=p.tries;s.accepted+=p.accepts;s.up+=p.up;s.joint+=p.coupled;s.cuts+=p.cutTries;s.fit+=p.cutFit;s.wins+=p.cutWin;s.failure+=fail;s.cbs+=p.searchCalls;s.roots+=p.searchRoots;s.nodes+=p.searchNodes;s.improved+=p.searchImproved;s.gain+=p.searchSaved;s.groups+=p.groupCalls;s.groupFit+=p.groupFit;s.groupGain+=p.groupGain;}
}

} // namespace routing
