// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/refine/move.hpp"
#include "routing/config/config.hpp"
#include "routing/construct/planning.hpp"
#include "routing/core/geometry.hpp"
#include "routing/core/layout.hpp"
#include "routing/core/math.hpp"
#include "routing/parallel/team.hpp"
#include "routing/parallel/worker.hpp"
#include "routing/refine/anneal.hpp"
#include "routing/refine/compaction.hpp"
#include "routing/refine/weave.hpp"
#include "routing/schedule/clock.hpp"

namespace routing {

 // Translate an intervening via column together with the planar leads at its
 // two ends. Each donor retains its original layer sequence and fixed ports.
bool CorridorCompactor::shiftColumn(int contact,int depth){
   int n=a.owner[contact],top=contact,bot=contact;
   while(a.interior(top) && a.parent[top]%WH==top%WH)top=a.parent[top];
   while(a.interior(bot) && a.kid[bot]%WH==bot%WH)bot=a.kid[bot];
   if(top==bot)return false;
   int head=top,tail=bot,reach=2+w.rnd(4);
   for(int i=0;i<reach && a.interior(head) && pz[a.parent[head]]==pz[top];i++)head=a.parent[head];
   for(int i=0;i<reach && a.interior(tail) && pz[a.kid[tail]]==pz[bot];i++)tail=a.kid[tail];
   if(reservation[head] || reservation[tail])return false;
   vector<int> old{tail};
   for(int v=tail;v!=head;){v=a.parent[v];old.push_back(v);}
   reverse(old.begin(),old.end());markOld(old);
   int best=100000000;vector<int> winner;
   for(int dy=-3;dy<=3;dy++)for(int dx=-3;dx<=3;dx++){
     int x=px[contact]+dx,y=py[contact]+dy;
     if(x<0 || x>=W || y<0 || y>=H || !(dx || dy) || abs(dx)+abs(dy)>3)continue;
     for(int turn=0;turn<4;turn++){
       vector<int> path{head};
       auto walk=[&](int end,int yFirst){
         for(int j=0;j<2;j++){
           int dim=(j+yFirst)%2,step=dim?W:1;
           int diff=dim?py[end]-py[path.back()]:px[end]-px[path.back()];
           for(int k=0;k<abs(diff);k++)path.push_back(path.back()+(diff>0?step:-step));
         }
       };
       walk(pz[top]*WH+y*W+x,turn%2);
       for(int z=pz[top];z!=pz[bot];){z+=pz[top]<pz[bot]?1:-1;path.push_back(z*WH+y*W+x);}
       walk(tail,turn/2);
       int cost=0;
       for(size_t j=1;j<path.size();j++){
         int v=path[j],m=a.owner[v];
         if(reservation[v] || ((pin[v]>=0 || (partialLayout && w.excluded(v,n))) && v!=tail) || (m==n && ownMark[v]!=stamp)){cost=best;break;}
         cost+=delay(v,path[j-1])*a.load[tail];
         if(m>=0 && m!=n){int f=passage(v,depth);if(f<0){cost=best;break;}cost+=f+3;}
         if(cost>=best)break;
       }
       if(cost<best){best=cost;winner=move(path);}
     }
   }
   if(winner.empty())return false;
   busy[n]=true;++numShoves;deepShoves+=(depth>1);
   bool ok=clear(winner,n,depth+1);
   if(ok)splice(n,old,winner);
   busy[n]=false;return ok;
 }

bool CorridorCompactor::shortBand(){
   auto &b=*band;
   b.bandLimit=maxDepth+1;bool fit=b.solve();b.bandLimit=0;
   if(!fit || b.netsTouched.size()>10)return false;
   for(int g:b.touched)if(b.level[g]>maxDepth+1)return false;
   for(int id:b.ports)if(abs(b.signedPos(b.pos(id))-b.ax->port[id].old)>3)return false;
   return true;
 }

int CorridorCompactor::quote(int v){
   if(quoteTag[v]==quoteEpoch)return quoteFee[v];
   int best=100000000;
   if(pin[v]<0 && fast(v)){
     for(int d=0;d<4;d++){
       int fee=1+(preferred>=0 && preferred!=d?3:0);
       int at=v;
       for(int step=1;step<=3;step++){
         at=adj[at][d];if(at<0 || pin[at]>=0 || a.owner[at]==leadNet)break;
         if(a.owner[at]<0){best=min(best,fee);break;}
         fee+=1+min(4,a.load[at]);
       }
     }
   }
   quoteTag[v]=quoteEpoch;return quoteFee[v]=best==100000000?-1:best;
 }

bool CorridorCompactor::shiftBand(int n,const vector<int>&old,const vector<int>&path){
   if(!band)readyBand();
   auto &b=*band;b.seed=n;b.old=old;b.route=path;
   int seedDelta=0;
   if(n>=0){
     b.loV=old.front();b.hiV=old.back();
     int dist=0;for(size_t i=1;i<path.size();i++)dist+=delay(path[i-1],path[i]);
     seedDelta=a.load[b.hiV]*(dist-a.depth[b.hiV]+a.depth[path.front()]);
   }
   int best=100000000,dir=-1;
   for(int d=0;d<4;d++){
     labelBand(d);
     if(shortBand()){
       int delta=b.collateral()+seedDelta;
       if(delta<best){best=delta;dir=d;}
     }
   }
   if(dir<0 || (best>0 && (temp<=0 || generate_canonical<double,32>(w.rng)>=routeExp(-best/temp))))return false;
   labelBand(dir);if(!shortBand())return false;
   int touched=b.netsTouched.size(),deep=0;
   for(int g:b.touched)deep+=b.level[g]>1;
   if(!b.commit(best))return false;
   numShoves+=touched;deepShoves+=deep>0;paid=true;return true;
 }

 // Some intervals have to move in opposite directions. Hold the entire
 // incoming path vacant while pushing one connected set at a time; retain
 // a snapshot of every donor until the new target branch has been priced.
bool CorridorCompactor::mixedBand(int n,const vector<int>&old,const vector<int>&path){
   auto &b=*band;
   b.seed=n;b.route=path;b.old=old;b.partial=true;
   int before=a.score,dep=0,width=0;
   bool fit=false;
   for(int stage=0;stage<=8;stage++){
     int donor=-1,hit=0;
     for(int v:path)if(a.owner[v]>=0 && a.owner[v]!=n && w.rnd(++hit)==0)donor=a.owner[v];
     if(donor<0){
       int delta=a.score-before;
       if(n>=0){
         int length=0;for(size_t j=1;j<path.size();j++)length+=delay(path[j],path[j-1]);
         delta+=a.load[old.back()]*(a.depth[path.front()]+length-a.depth[old.back()]);
       }
       fit=(delta<=0 || (temp>0 && generate_canonical<double,32>(w.rng)<routeExp(-delta/temp)));
       if(fit && n>=0){splice(n,old,path);w.forget();}
       break;
     }
     if(stage==8 || b.savedNets.size()>12)break;
     b.focus=donor;
     int choice=-1,cheapest=100000000;
     for(int dir=0;dir<4;dir++){
       labelBand(dir);
       if(!shortBand())continue;
       int cost=b.collateral();
       if(cost<cheapest){cheapest=cost;choice=dir;}
     }
     if(choice<0)break;
     labelBand(choice);if(!shortBand())break;
     int count=b.netsTouched.size(),nested=0;
     for(int g:b.touched)nested|=b.level[g]>1;
     if(!b.commit(cheapest))break;
     width+=count;dep+=nested;
   }
   b.focus=-1;b.partial=false;
   if(!fit){b.restoreMixed();return false;}
   for(int m:b.savedNets)b.saved[m].reset();b.savedNets.clear();
   b.refresh();numShoves+=width;deepShoves+=dep;paid=true;return true;
 }

 // A shallow side track is cheaper when it already has free space. The exact
 // charge is evaluated after every affected net has its new tree installed.
int CorridorCompactor::passage(int v,int depth)const{
   if(depth>=maxDepth || busy[a.owner[v]])return -1;
   if(!movable(v))return movableColumn(v)?(3+shovePrice)*min(4,a.load[v]):-1;
   int p=a.parent[v],k=a.kid[v];
   int dir=(px[p]!=px[k])?2:0;
   int occupied=2;
   for(int j=dir;j<dir+2;j++){
     int side=adj[v][j];
     if(side>=0 && !reservation[side] && a.owner[side]<0)--occupied;
   }
   return (1+occupied)*shovePrice*min(4,a.load[v]);
 }

void CorridorCompactor::splice(int n,const vector<int>&old,const vector<int>&path){
   markOld(old);
   Edges e;e.reserve(a.trees[n]->edges.size()+path.size());
   for(auto edge:a.trees[n]->edges){
     int v=edge.first;
     if(v==old.back()){
       for(size_t i=1;i<path.size();i++)e.emplace_back(path[i],path[i-1]);
     }else if(v==old.front() || ownMark[v]!=stamp)e.push_back(edge);
   }
   w.replace(n,move(e));
 }

 // A displaced port-to-port section stays on its original layer, inside a
 // Manhattan tube of radius 1..3. Endpoints always belong to the retained tree.
bool CorridorCompactor::shove(int contact,int depth){
   int n=a.owner[contact];
   if(busy[n] || depth>maxDepth || numShoves>=14)return false;
   if(!movable(contact))return movableColumn(contact) && shiftColumn(contact,depth);
   vector<int> old{contact};
   int reach=2+w.rnd(7);
   auto extend=[&](int v,bool up){
     for(int i=0;i<36;i++){
       if(!movable(v) || (i>=reach && !reservation[v]))break;
       v=up?a.parent[v]:a.kid[v];old.push_back(v);
     }
   };
   extend(contact,true);
   reverse(old.begin(),old.end());
   extend(contact,false);
   if(reservation[old.front()] || reservation[old.back()])return false;
   int start=old.front(),goal=old.back(),radius=1+w.rnd(3);
   markOld(old);
   for(int v:old){
     for(int dy=-radius;dy<=radius;dy++){
       int y=py[v]+dy;if(y<0 || y>=H)continue;
       int r=radius-abs(dy);
       for(int x=max(0,px[v]-r);x<=min(W-1,px[v]+r);x++)
         tube[pz[v]*WH+y*W+x]=stamp;
     }
   }
   auto &q=w.q;q.reset();q.push(start,-1,0,xyDist(start,goal)*ld[pz[start]]);
   int u;
   while((u=q.pop())>=0 && u!=goal){
     for(int j=0;j<4;j++){
       int v=adj[u][j];
       if(v<0 || tube[v]!=stamp || reservation[v] || q.closed[v]==q.epoch)continue;
       int m=a.owner[v],cost=ld[pz[v]];
       if(m==n && ownMark[v]!=stamp)continue;
       if((pin[v]>=0 || (partialLayout && w.excluded(v,n))) && v!=goal)continue;
       if(m>=0 && m!=n){
         int fee=passage(v,depth);
         if(fee<0)continue;
         cost+=fee;
       }
       q.push(v,u,q.d[u]+cost,xyDist(v,goal)*ld[pz[v]]);
     }
   }
   if(u!=goal)return false;
   auto path=pathTo(goal);
   busy[n]=true;++numShoves;deepShoves+=(depth>1);
   bool ok=clear(path,n,depth+1);
   if(ok)splice(n,old,path);
   busy[n]=false;
   return ok;
 }

int CorridorCompactor::choose(){
   if(followTries>0){
     --followTries;
     if(a.owner[follow]==followNet && a.parent[follow]>=0 && pz[a.parent[follow]]==pz[follow])return follow;
   }
   int pick=-1,highest=0;
   for(int i=0;i<4;i++){
     int n=w.rnd(N);if(!longNet[n])continue;
     for(auto [v,p]:a.trees[n]->edges){
       if(p<0 || fast(v) || pz[v]!=pz[p] || envelopes[n].pinDistance[v%WH]<=2)continue;
       int value=(ld[pz[v]]-ld[L/2])*(1+w.rnd(32))*min(5,a.load[v]);
       if(value>highest || (value==highest && !w.rnd(3))){pick=v;highest=value;}
     }
   }
   return pick;
 }

bool CorridorCompactor::pull(int anchor){
   int n=a.owner[anchor];
   auto old=slowChain(anchor);
   if(old.size()>9 && w.rnd(3)==0){
     // Give a partially open track a fixed port on the slow segment. This
     // makes a local lift possible even when the far end is still closed.
     size_t mid=find(old.begin(),old.end(),anchor)-old.begin();
     if(w.rnd(2) && mid>=4)old.resize(mid+1);
     else if(mid>0 && mid+4<old.size())old.erase(old.begin(),old.begin()+mid-1);
   }
   int pad=w.rnd(8);
   if(pad){
     vector<int> extra;
     int h=old.front(),t=old.back();
     for(int i=0;i<pad && a.interior(h) && fast(h);i++){h=a.parent[h];extra.push_back(h);}
     reverse(extra.begin(),extra.end());old.insert(old.begin(),extra.begin(),extra.end());
     for(int i=0;i<pad && a.interior(t) && fast(t);i++){t=a.kid[t];old.push_back(t);}
   }
   int start=old.front(),goal=old.back(),len=a.depth[goal]-a.depth[start];
   bool reroot=!partialLayout && reattach && w.rnd(100)<reattach;
   if(!reroot && len<=lower(start,goal))return false;
   int access=1+w.rnd(5),halo=3+w.rnd(6),load=max(1,a.load[goal]);
   int xmin=min(px[start],px[goal])-halo,xmax=max(px[start],px[goal])+halo;
   int ymin=min(py[start],py[goal])-halo,ymax=max(py[start],py[goal])+halo;
   auto &q=w.q;markOld(old);q.reset();q.push(start,-1,a.depth[start]*load,lower(start,goal)*load);
   if(reroot){
     for(auto [v,p]:a.trees[n]->edges){
       if(v==goal || (p>=0 && detached[p]==quoteEpoch)){detached[v]=quoteEpoch;continue;}
       if(ownMark[v]==stamp || (!fast(v) && xyDist(v,start)>access))continue;
       if(px[v]<xmin || px[v]>xmax || py[v]<ymin || py[v]>ymax)continue;
       int price=load*a.depth[v],bound=load*lower(v,goal);
       if(price+bound<=a.depth[goal]*load+12)q.push(v,-1,price,bound);
     }
   }
   int u,visits=0;
   while((u=q.pop())>=0 && u!=goal){
     if(++visits>2200 || q.lo>a.depth[goal]*load+35)return false;
     for(int j=0;j<6;j++){
       int v=adj[u][j];if(v<0 || q.closed[v]==q.epoch)continue;
       if(px[v]<xmin || px[v]>xmax || py[v]<ymin || py[v]>ymax)continue;
       if(!fast(v) && min(xyDist(v,start),xyDist(v,goal))>access)continue;
       if(reroot && v==start)continue;
       if(partialLayout && w.excluded(v,n) && v!=goal)continue;
       int m=a.owner[v],cost=load*delay(u,v);
       if(m==n && ownMark[v]!=stamp)continue;
       if((pin[v]>=0 || (partialLayout && w.excluded(v,n))) && v!=goal)continue;
       if(m>=0 && m!=n){
         if(!fast(v))continue;
         int fee=partialLayout?-1:quote(v),local=passage(v,0);
         if(fee<0 || (local>=0 && local<fee))fee=local;
         if(fee<0)continue;
         cost+=max(1,fee/(a.owner[u]==m?3:1));
       }
       if(!fast(v) && pz[u]==pz[v])cost+=(2+int(preferred>=0)*2)*load;
       q.push(v,u,q.d[u]+cost,lower(v,goal)*load);
     }
   }
   if(u!=goal)return false;
   auto path=pathTo(goal);
   if(path==old || none_of(path.begin(),path.end(),fast))return false;
   int obstacles=0;
   for(int v:path)obstacles+=(a.owner[v]>=0 && a.owner[v]!=n);
   if(!obstacles){
     splice(n,old,path);
     if(path.front()!=start)w.prune(n);
     return true;
   }
   if(!partialLayout && obstacles<=3 && !w.rnd(2)){
     if(clear(path,n,1)){
       splice(n,old,path);
       if(path.front()!=start)w.prune(n);
       return true;
     }
     w.rollback();numShoves=0;deepShoves=0;
   }
   if(!partialLayout && (shiftBand(n,old,path) || mixedBand(n,old,path))){
     if(path.front()!=start){w.prune(n);w.forget();}
     return true;
   }
   if(!clear(path,n,1))return false;
   splice(n,old,path);if(path.front()!=start)w.prune(n);return true;
 }

 // Restrict the transaction to the newest terminal branch. Keep the complete
 // pre-attachment scaffold, including its pending ports, and let A* start at
 // any retained site. Only non-pin interior vertices of this branch disappear.
bool CorridorCompactor::newLanding(int n,int tip,const Ptr &retained,int initial){
   int cap=a.depth[tip];
   ++stamp;
   for(auto [v,p]:retained->edges)ownMark[v]=stamp;
   int seen=0;
   for(int v=tip;ownMark[v]!=stamp;v=a.parent[v]){
     if(v!=tip && (pin[v]>=0 || a.child[v]!=1))return false;
     if(a.parent[v]<0 || ++seen>128)return false;
   }
   if(!seen || retained->edges.size()+seen!=a.trees[n]->edges.size())return false;
   w.save(n);a.remove(n);a.put(n,retained);
   bool fit=false;
   auto &q=w.q;q.reset();
   for(auto [v,p]:retained->edges)if(a.depth[v]+lower(v,tip)<cap)
     q.push(v,-1,a.depth[v],lower(v,tip));
   int u,visits=0;
   while((u=q.pop())>=0 && u!=tip){
     if(++visits>1700 || q.lo>cap+24)break;
     for(int j=0;j<6;j++){
       int v=adj[u][j];if(v<0 || q.closed[v]==q.epoch || a.owner[v]==n || w.excluded(v,n))continue;
       if(pin[v]>=0 && v!=tip)continue;
       int cost=delay(v,u);
       if(pz[u]==pz[v] && !fast(v))cost+=(ld[pz[v]]-ld[L/2])/2;
       int m=a.owner[v];
       if(m>=0){
         int price=passage(v,0);if(price<0)continue;
         cost+=max(1,price/(a.owner[u]==m?4:2));
       }
       q.push(v,u,q.d[u]+cost,lower(v,tip));
     }
   }
   if(u==tip){
     auto path=pathTo(tip);
     if(clear(path,n,1)){
       Edges edges=retained->edges;
       for(size_t i=1;i<path.size();i++)edges.emplace_back(path[i],path[i-1]);
       w.replace(n,move(edges));fit=a.score<initial;
     }
   }
   if(fit)w.forget();else w.rollback();
   return fit;
 }

bool CorridorCompactor::openCorridor(int anchor){
   int k=px[anchor]==px[a.parent[anchor]]?2:0;
   int z=L/2-w.rnd(L%2?1:2);
   int center=z*WH+anchor%WH;
   int side=w.rnd(5)-2;
   for(int j=0;j<abs(side);j++){
     center=adj[center][(k^2)+(side>0)];
     if(center<0)return false;
   }
   // Find two scattered vacancies on this row or column, with at least one
   // movable wire between them. Clearing the interval joins the two gaps.
   vector<int> line{center};
   for(int dir=0;dir<2;dir++){
     int v=center;
     for(int i=0;i<3+int(dir)*2;i++){
       v=adj[v][k+dir];if(v<0)break;
       line.push_back(v);
     }
     if(!dir)reverse(line.begin(),line.end());
   }
   // Select one gap between successive free cells. Opening it joins
   // two vacancy runs even when a longer part of the row is immovable.
   vector<pair<int,int>> gaps;int prev=-1;
   for(int i=0;i<(int)line.size();i++){
     if(a.owner[line[i]]<0){
       if(prev>=0 && i>prev+1)gaps.emplace_back(prev,i);
       prev=i;
     }else if(busy[a.owner[line[i]]])prev=-1;
   }
   if(gaps.empty())return false;
   auto [l,r]=gaps[w.rnd(gaps.size())];vector<int> corridor(line.begin()+l,line.begin()+r+1);
   if(shiftBand(-1,{},corridor) || mixedBand(-1,{},corridor))return true;
   for(int v:corridor)if(a.owner[v]>=0 && !movable(v) && !movableColumn(v))return false;
   return clear(corridor,-1,1);
 }

bool CorridorCompactor::step(double temperature){
   if(L<4 || L%2 || !N)return false;
   int anchor=choose();if(anchor<0)return false;
   int n=a.owner[anchor],before=a.score;
   band=nullptr;++quoteEpoch;leadNet=n;paid=false;temp=temperature;
   preferred=w.rnd(3)?w.rnd(4):-1;
   numShoves=deepShoves=0;shovePrice=1+w.rnd(5);busy[n]=true;
   bool pure=followTries==0 && w.rnd(100)<purePercent;
   if(pure)++stats.corridorTries;else ++stats.pullTries;
   bool fit=pure?openCorridor(anchor):pull(anchor);
   busy[n]=false;
   MoveTrial trial(w,before,fit);
   int delta=trial.delta();
   if(!trial || (!paid && delta>0 && (temperature<=0 || generate_canonical<double,32>(w.rng)>=routeExp(-delta/temperature)))){
     trial.reject();return false;
   }
   trial.apply();
   if(pure){++stats.corridors;follow=anchor;followNet=n;followTries=3;}
   else ++stats.pulls;
   stats.shoves+=numShoves;stats.recursive+=deepShoves;stats.up+=(delta>0);stats.delta+=delta;
   return true;
 }

void pullFreshBranch(Worker &w,Layout &layout,int n,int tip,double limit,const Ptr &retained){
 const static int tries=clamp(config.FRESH,0,60);
 const static int reland=config.RELAND;
 if(!tries || (omp_get_thread_num()%4>=config.FRESHWORK) || seconds()>=limit || layout.owner[tip]!=n)return;
 vector<int> anchors;
 for(int v=tip;layout.parent[v]>=0;v=layout.parent[v]){
   int p=layout.parent[v];
   if(pz[p]==pz[v] && !CorridorCompactor::fast(v) && envelopes[n].pinDistance[v%WH]>2)anchors.push_back(v);
   if(p!=nets[n].root && !layout.interior(p))break;
 }
 if(anchors.empty())return;
 bool large=false;
 auto &net=nets[n];
 for(int s:net.sink){
   if(CorridorCompactor::xyDist(s,net.root)>16)large=true;
   if(!large)for(int t:net.sink)if(CorridorCompactor::xyDist(s,t)>16)large=true;
 }
 if(!large)return;
 w.forget();
 bool exchange=&w.a!=&layout,building=w.building;
 if(exchange)swap(w.a,layout);
 w.building=true;
 auto& reusable=w.freshCompactor;
 if(!reusable)reusable=make_shared<CorridorCompactor>(w,true);
 auto &c=*reusable;c.partialLayout=true;c.busy[n]=true;c.leadNet=n;
 int before=w.a.score;
 bool accepted=false;
 for(int j=0;j<tries && seconds()<limit;j++){
   int anchor=anchors[w.rnd(anchors.size())];
   ++c.quoteEpoch;c.numShoves=c.deepShoves=0;c.shovePrice=1+w.rnd(4);
   if(reland && j==0){
     if(c.newLanding(n,tip,retained,before)){accepted=true;break;}
     continue;
   }
   if(c.pull(anchor) && w.a.score<before){
     w.forget();accepted=true;break;
   }
   w.rollback();
 }
 int saved=before-w.a.score;c.busy[n]=false;
 w.building=building;
 if(exchange)swap(w.a,layout);
 #pragma omp critical(fresh_stats)
 {++compactionCounters->freshCalls;compactionCounters->freshFits+=accepted;compactionCounters->freshSaved+=saved;}
}

void compactWindow(Worker &w,double stop,bool shared){
 if(shared)sync(w);
 w.forget();CorridorCompactor c(w,!shared);
 int best=w.a.score;auto keep=w.a.trees;
 double begin=seconds(),span=max(.0001,stop-begin),nextMix=begin+.06;
 double heat=config.HEAT.compact*(.55+.90*(omp_get_thread_num()%8)/7.);
 for(double now=begin;now<stop;now=seconds()){
   c.step(heat*routeExp(-2.5*(now-begin)/span));
   if(w.a.score<best){best=w.a.score;keep=w.a.trees;}
   if(shared && now>nextMix){
     recombine(w,true);nextMix=now+.06;
     if(w.a.score<best){best=w.a.score;keep=w.a.trees;}
   }
 }
 restoreTrees(w.a,keep);
 if(shared)recombine(w,false);
}

} // namespace routing
