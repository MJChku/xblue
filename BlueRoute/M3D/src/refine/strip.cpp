// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/refine/move.hpp"
#include "routing/core/geometry.hpp"
#include "routing/parallel/worker.hpp"
#include "routing/schedule/clock.hpp"

namespace routing {

bool Worker::repack(int center){
   int width=gridLength(3+rnd(9)),height=gridLength(3+rnd(9)),z=pz[center];
   int x0=max(0,px[center]-width),x1=min(W-1,px[center]+width);
   int y0=max(0,py[center]-height),y1=min(H-1,py[center]+height);
   auto inside=[&](int v){return px[v]>=x0 && px[v]<=x1 && py[v]>=y0 && py[v]<=y1;};
   vector<Segment> segs;
   int limit=3+rnd(9);
   auto add=[&](int v){
     if(v<0 || a.owner[v]<0 || segmentId[v]>=0 || !a.interior(v))return;
     int head=a.parent[v],tail=a.kid[v],n=a.owner[v];
     while(inside(head) && a.interior(head))head=a.parent[head];
     while(inside(tail) && a.interior(tail))tail=a.kid[tail];
     if(segmentId[tail]>=0 || (!a.child[tail] && a.parent[head]<0 && a.child[head]==1))return;
     Segment seg{n,head,tail,a.load[v],a.depth[tail]-a.depth[head],{},{}};
     if(!seg.weight)return;
     for(int u=a.parent[tail];u!=head;u=a.parent[u]){
       if(segmentId[u]>=0)return;
       seg.inside.push_back(u);
     }
     for(int u:seg.inside)segmentId[u]=segs.size();
     segs.push_back(move(seg));
   };
   add(center);
   // Sample nearby wires, with extra samples along the first selected chain.
   for(int k=0;k<limit*6 && (int)segs.size()<limit;k++){
     int u=center;
     if(!segs.empty() && rnd(4))u=segs[0].inside[rnd(segs[0].inside.size())];
     int xx=px[u]+rnd(7)-3,yy=py[u]+rnd(7)-3;
     if(xx<x0 || xx>x1 || yy<y0 || yy>y1)continue;
     add((rnd(3)?rnd(L):z)*WH+yy*W+xx);
   }
   if(segs.empty())return false;
   vector<int> order(segs.size());iota(order.begin(),order.end(),0);
   shuffle(order.begin(),order.end(),rng);
   if(rnd(2))stable_sort(order.begin(),order.end(),[&](int i,int j){return segs[i].weight>segs[j].weight;});
   int delta=0,rotation=rnd(6),before=energy();bool ok=true;
   for(auto &s:segs)for(int u:s.inside)a.owner[u]=-1;
   for(int i:order){
     auto &s=segs[i];
     q.reset();q.push(s.head,-1,0,lower(s.head,s.tail));
     int u;
     while((u=q.pop())>=0 && u!=s.tail){
       if(q.lo>s.cost+24){u=-1;break;}
       for(int k=0;k<6;k++){
         int v=adj[u][(k+rotation)%6];if(v<0 || q.closed[v]==q.epoch)continue;
         if(v!=s.tail && (a.owner[v]>=0 || pin[v]>=0 ||
           px[v]<x0-2 || px[v]>x1+2 || py[v]<y0-2 || py[v]>y1+2))continue;
         q.push(v,u,q.d[u]+delay(u,v),lower(v,s.tail));
       }
     }
     if(u<0){ok=false;break;}
     delta+=(q.d[s.tail]-s.cost)*s.weight;
     for(u=q.par[s.tail];u!=s.head;u=q.par[u]){s.route.push_back(u);a.owner[u]=s.net;}
   }
   for(auto &s:segs)for(int u:s.route)a.owner[u]=-1;
   for(auto &s:segs)for(int u:s.inside)a.owner[u]=s.net;
   if(ok && delta<=threshold+4*bias){
     vector<int> affected;
     vector<Edges> replacements;
     for(int i=0;i<(int)segs.size();i++){
       auto &s=segs[i];segmentId[s.tail]=i;
       if(find(affected.begin(),affected.end(),s.net)==affected.end())affected.push_back(s.net);
     }
     for(int n:affected){
       Edges e;
       for(auto [v,p]:a.trees[n]->edges){
         int i=segmentId[v];
         if(i<0){e.emplace_back(v,p);continue;}
         auto &s=segs[i];if(v!=s.tail)continue;
         int prev=s.head;
         for(auto it=s.route.rbegin();it!=s.route.rend();it++){e.emplace_back(*it,prev);prev=*it;}
         e.emplace_back(v,prev);
       }
       replacements.push_back(move(e));
     }
     for(int n:affected){save(n);a.remove(n);}
     for(int i=0;i<(int)affected.size();i++)replace(affected[i],move(replacements[i]));
     for(auto &s:segs)segmentId[s.tail]=-1;
   }
   for(auto &s:segs)for(int u:s.inside)segmentId[u]=-1;
   if(!ok || delta>threshold+4*bias)return false;
   if(energy()>before+8*threshold){rollback();return false;}
   return true;
 }

bool Worker::strip(int center,int along,int across,int length,bool ties){
   int stride[]={1,W,WH},dims[]={W,H,L},coord[]={px[center],py[center],pz[center]};
   int ds=stride[along],dt=stride[across];
   int wide=min(dims[across],across==2?6:min(8,gridLength(6)));
   int len=min(along==2?length:gridLength(length),dims[along]);
   int offset=max(0,min(dims[across]-wide,coord[across]-rnd(wide)));
   int left=max(0,min(dims[along]-len,coord[along]-rnd(len)));
   int base=center+(offset-coord[across])*dt+(left-coord[along])*ds;
   vector<vector<ColumnChain>> columns(len);vector<vector<Tracks>> cuts(len+1);
   vector<ColumnChain*> groups;
   for(int x=0;x<=len;x++){
     int slots[8],count=0;
     if(x && x<len)for(int j=0;j<wide;j++){
       int v=base+x*ds+j*dt,u=v-ds;
       if(a.owner[v]>=0 && a.owner[u]==a.owner[v] && (a.parent[v]==u || a.parent[u]==v))slots[count++]=j;
     }
     for(int mask=0;mask<(1<<wide);mask++)if(__builtin_popcount((unsigned)mask)==count){
       Tracks state;int k=0;
       for(int j=0;j<wide;j++)if(mask&(1<<j))state.at[slots[k++]]=j;
       cuts[x].push_back(state);
     }
   }
   int oldCost=0;
   for(int x=0;x<len;x++){
     int b=base+x*ds;
     for(int j=0;j<wide;){
       int v=b+j*dt,n=a.owner[v];
       if(n<0){j++;continue;}
       int lo=j,hi=j;
       while(hi+1<wide){
         int u=b+hi*dt,next=u+dt;
         if(a.owner[next]!=n || (a.parent[next]!=u && a.parent[u]!=next))break;
         hi++;
       }
       ColumnChain c{n,b,lo,hi,-1,{0,lo,0},{}};
       for(int k=lo;k<=hi;k++){
         int u=b+k*dt,p=a.parent[u];
         if(p<0 || !((k>lo && p==u-dt) || (k<hi && p==u+dt))){
           c.input={(x && p>=0 && p==u-ds)?1:((x+1<len && p==u+ds)?2:0),k,0};c.entryParent=p;
         }
         if(terminal[u]==n)c.out.push_back({0,k,1});
         for(int h:adj[u])if(h>=0 && a.owner[h]==n && a.parent[h]==u){
           if((k>lo && h==u-dt) || (k<hi && h==u+dt))continue;
           c.out.push_back({x && h==u-ds?1:(x+1<len && h==u+ds?2:0),k,a.load[h]});
         }
       }
       columns[x].push_back(move(c));j=hi+1;
     }
   }
   auto at=[](Port p,const Tracks& l,const Tracks& r){
     return p.side==1?int(l.at[p.slot]):(p.side==2?int(r.at[p.slot]):p.slot);
   };
   auto evaluate=[&](int x,const Tracks&l,const Tracks&r){
     int occupied=-1,cost=0;
     for(auto &c:columns[x]){
       int start=at(c.input,l,r),low=start,high=start;
       int unit=across==2?via:ld[pz[c.base]];
       for(Port p:c.out){
         int pos=at(p,l,r);low=min(low,pos);high=max(high,pos);
         cost+=p.weight*unit*abs(pos-start);
         if(p.side)cost+=p.weight*ld[pz[c.base+pos*dt]];
       }
       if(low<=occupied)return 10000000;
       occupied=high;
     }
     return cost;
   };
   Tracks same;for(int j=0;j<wide;j++)same.at[j]=j;
   int scale=ties?64:1;
   for(int x=0;x<len;x++){
     oldCost+=evaluate(x,same,same);
     for(auto &r:cuts[x+1]){
       int best=1000000000;
       for(int k=0;k<(int)cuts[x].size();k++){
         auto &l=cuts[x][k];if(l.cost>=best)continue;
         int c=evaluate(x,l,r);
         if(c>=10000000)continue;
         int score=l.cost+scale*c;
         if(score<best){best=score;r.prev=k;}
       }
       r.cost=best+(ties?rnd(4):0);
     }
   }
   if(cuts[len][0].prev<0 || cuts[len][0].cost/scale>oldCost ||
      (!ties && cuts[len][0].cost>=oldCost))return false;
   vector<int> state(len+1);
   for(int x=len-1;x>=0;x--)state[x]=cuts[x+1][state[x+1]].prev;
   vector<int> affected;
   vector<Edges> chains;
   for(int x=0;x<len;x++){
     auto &l=cuts[x][state[x]],&r=cuts[x+1][state[x+1]];
     for(auto &c:columns[x]){
       int in=at(c.input,l,r),low=in,high=in;bool moved=in!=c.input.slot;
       for(Port p:c.out){int pos=at(p,l,r);low=min(low,pos);high=max(high,pos);moved|=pos!=p.slot;}
       if(!moved && low==c.lo && high==c.hi)continue;
       int oldEntry=c.base+c.input.slot*dt,nextEntry=c.base+in*dt;
       int gi=chains.size();groups.push_back(&c);
       for(int j=c.lo;j<=c.hi;j++)segmentId[c.base+j*dt]=gi;
       Edges e{{nextEntry,c.input.side?nextEntry+(c.entryParent-oldEntry):c.entryParent}};
       for(int j=in-1;j>=low;j--)e.emplace_back(c.base+j*dt,c.base+(j+1)*dt);
       for(int j=in+1;j<=high;j++)e.emplace_back(c.base+j*dt,c.base+(j-1)*dt);
       chains.push_back(move(e));
       if(find(affected.begin(),affected.end(),c.net)==affected.end())affected.push_back(c.net);
     }
   }
   vector<Edges> trees;
   bool whole=false;
   for(int n:affected){
     Edges e;bool kept=false;
     for(auto [v,p]:a.trees[n]->edges){
       int i=segmentId[v];
       if(i<0){e.emplace_back(v,p);kept=true;continue;}
       auto c=groups[i];if(v!=c->base+c->input.slot*dt)continue;
       e.insert(e.end(),chains[i].begin(),chains[i].end());
     }
     whole|=!kept;trees.push_back(move(e));
   }
   for(auto c:groups)for(int j=c->lo;j<=c->hi;j++)segmentId[c->base+j*dt]=-1;
   if(whole || affected.empty())return false;
   for(int n:affected){save(n);a.remove(n);}
   int scoreBefore=0;for(int n:affected)scoreBefore+=original[n]->score;
   for(int i=0;i<(int)affected.size();i++)replace(affected[i],move(trees[i]));
   for(int n:affected)scoreBefore-=a.trees[n]->score;
   if(scoreBefore<(ties?0:1)){rollback();return false;}
   return true;
 }

bool Worker::fitChain(int m,int v,int allowance){
   if(a.owner[v]!=m || !a.interior(v))return false;
   int span=5+rnd(27),head=a.parent[v],tail=a.kid[v];
   for(int k=0;k<span && a.interior(head);k++)head=a.parent[head];
   for(int k=0;k<span && a.interior(tail);k++)tail=a.kid[tail];
   if(a.parent[head]<0 && !a.child[tail] && a.child[head]==1){
     head=a.kid[head];if(head==tail || head==a.parent[tail])return false;
   }
   int cost=a.depth[tail]-a.depth[head],weight=a.load[tail];
   vector<int> old;
   for(int u=a.parent[tail];u!=head;u=a.parent[u]){a.owner[u]=-1;old.push_back(u);}
   q.reset();q.push(head,-1,0,8*lower(head,tail));int u;
   int rotate=rnd(6),discount=1+rnd(3);
   while((u=q.pop())>=0 && u!=tail){
     if(q.lo>8*(cost+allowance)+3*cost){u=-1;break;}
     for(int j=0;j<6;j++){
       int k=j+rotate;if(k>=6)k-=6;
       int t=adj[u][k];if(t<0 || q.closed[t]==q.epoch ||
          (t!=tail && (a.owner[t]>=0 || pin[t]>=0)))continue;
       q.push(t,u,q.d[u]+8*delay(u,t)+(vacant[t]==vacancyEpoch?0:discount),8*lower(t,tail));
     }
   }
   for(int t:old)a.owner[t]=m;
   if(u<0)return false;
   vector<int> path;bool uses=false;int newCost=0;
   for(int t=tail;t!=head;t=q.par[t]){
     path.push_back(t);uses|=vacant[t]==vacancyEpoch;newCost+=delay(t,q.par[t]);
   }
   if(!uses || (newCost-cost)*weight>allowance)return false;
   for(int t:old)a.owner[t]=-1;
   Edges e;
   for(auto edge:a.trees[m]->edges){
     if(edge.first==tail){
       int prev=head;
       for(auto it=path.rbegin();it!=path.rend();it++){e.emplace_back(*it,prev);prev=*it;}
     }else if(a.owner[edge.first]==m)e.push_back(edge);
   }
   for(int t:old)a.owner[t]=m;
   replace(m,move(e));forget();return true;
 }

bool Worker::vacancyMove(int n){
   ++vacancyTries;++vacancyEpoch;
   vector<Ptr> snap=a.trees;int before=energy();
   vector<pair<int,int>> around;
   for(auto [v,p]:snap[n]->edges){
     vacant[v]=vacancyEpoch;
     for(int u:adj[v])if(u>=0 && a.owner[u]>=0 && a.owner[u]!=n && a.interior(u))
       around.emplace_back(a.owner[u],u);
   }
   if(around.empty())return false;
   replace(n,{{nets[n].root,-1}});forget();
   int changed=0,goal=1+rnd(5);
   for(int k=0;k<16+goal*3 && changed<goal;k++){
     auto [m,v]=around[rnd(around.size())];
     if(fitChain(m,v,rnd(10)))changed++;
   }
   bool ok=changed>0;
   if(ok){
     vector<int> order=nets[n].sink;shuffle(order.begin(),order.end(),rng);
     share=4+rnd(5);importance=1;
     for(int t:order)if(a.owner[t]!=n){
       if(!branch(n,t,true,5,false)){ok=false;break;}
       forget();
     }
   }
   for(int m=0;m<N;m++)if(snap[m]!=a.trees[m]){
     modified.push_back(m);original[m]=move(snap[m]);
   }
   if(!ok || energy()>before+8*threshold){rollback();return false;}
   ++vacancyWins;return true;
 }

bool Worker::bundle(int n){
   ++bundledTries;
   int before=energy(),root=nets[n].root;auto old=a.trees[n];
   int viaPenalty=rnd(49),surfacePenalty=rnd(28),off=rnd(32);
   int sharedWeight=2+rnd(7),crossing=1+rnd(9);
   vector<int> terminals=nets[n].sink;shuffle(terminals.begin(),terminals.end(),rng);
   if(rnd(2))stable_sort(terminals.begin(),terminals.end(),[&](int i,int j){return lower(root,i)>lower(root,j);});
   save(n);a.remove(n);++bseq;
   for(int attempt=0;attempt<5;attempt++){
     ++virtualEpoch;
     Edges e{{root,-1}};virtualMark[root]=virtualEpoch;virtualDepth[root]=0;
     bool complete=true;
     for(int sink:terminals){
       if(virtualMark[sink]==virtualEpoch)continue;
       q.reset();for(auto [v,p]:e)q.push(v,-1,sharedWeight*virtualDepth[v],8*lower(v,sink));
       int u;
       while((u=q.pop())>=0 && u!=sink){
         int z=pz[u];
         for(int j=0;j<6;j++){
           int k=j+rotation;if(k>=6)k-=6;
           int v=adj[u][k];if(v<0 || denied[v]==bseq || q.closed[v]==q.epoch ||
             virtualMark[v]==virtualEpoch || (pin[v]>=0 && pin[v]!=n))continue;
           int cost=8*delay(u,v)+(k>=4?viaPenalty:((z+phase)%2!=k/2)*off);
           if(k<4 && (z==0 || z==L-1))cost+=surfacePenalty;
           if(a.owner[v]>=0){
             int price=2+estimate[v]+(!a.interior(v)?9:0);
             if(a.owner[u]==a.owner[v] && (a.parent[u]==v || a.parent[v]==u))price=(price+2)/3;
             cost+=1+crossing*price*max(1,a.load[v]);
           }
           if(jitter){unsigned h=v*2654435761u^noise;cost+=((h^(h>>12))&7)*jitter/5;}
           q.push(v,u,q.d[u]+cost,8*lower(v,sink));
         }
       }
       if(u<0){complete=false;break;}
       vector<int> path;
       for(u=sink;q.par[u]>=0;u=q.par[u])path.push_back(u);
       for(auto it=path.rbegin();it!=path.rend();it++){
         int v=*it;e.emplace_back(v,u);virtualMark[v]=virtualEpoch;
         virtualDepth[v]=virtualDepth[u]+delay(u,v);u=v;
       }
     }
     if(!complete)break;
     vector<int> path; ++lseq;
     for(auto [v,p]:e){path.push_back(v);locked[v]=lseq;}
     active=n;int failed=clearCorridor(n,path);
     if(failed<0){
       replace(n,move(e));
       if(energy()<=before+8*threshold){++bundledWins;return true;}
       int high=0,m=-1;for(int k:modified)if(k!=n && a.trees[k]->score-original[k]->score>high){
         high=a.trees[k]->score-original[k]->score;m=k;
       }
       rollback();if(m<0)return false;
       for(int v:path)if(a.owner[v]==m){failed=v;break;}
       if(failed<0)return false;
     }else rollback();
     forbidCrossing(failed);save(n);a.remove(n);
   }
   rollback();return false;
 }

const Move moves::vacancy{[](Worker& w, const MoveTarget& t) {
    return w.vacancyMove(t.net);
}};

const Move moves::strip{[](Worker& w, const MoveTarget& t) {
    return w.strip(t.vertex >= 0 ? t.vertex : nets[t.net].root, t.axis, t.across, 6+w.rnd(16), t.walk);
}};

} // namespace routing
