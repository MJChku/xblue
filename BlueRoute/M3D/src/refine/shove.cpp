// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/refine/move.hpp"
#include "routing/config/config.hpp"
#include "routing/core/geometry.hpp"
#include "routing/parallel/worker.hpp"
#include "routing/schedule/clock.hpp"

namespace routing {

bool Worker::displace(int c,int m,int recursion,int protectedNet){
   if((guardOn && guardNet[m]==guardEpoch) || !a.interior(c))return false;
   int first=a.parent[c],last=a.kid[c],left=0,right=0;
   while(a.interior(first) && left<radius){first=a.parent[first];++left;}
   while(a.interior(last) && right<radius){last=a.kid[last];++right;}
   if(locked[first]==lseq || locked[last]==lseq)return false;
   if(a.parent[first]<0 && a.child[last]==0 && (int)a.trees[m]->edges.size()==left+right+3)
     return false;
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
         if(!recursion || (guardOn && guardNet[other]==guardEpoch) || other==m || other==active || other==protectedNet || !a.interior(v))continue;
         penalty=1+(estimate[v]+3)*a.load[v]/max(1,a.load[c]);
       }
       if(px[v]<x0 || px[v]>x1 || py[v]<y0 || py[v]>y1)continue;
       q.push(v,u,q.d[u]+delay(u,v)+penalty,lower(v,last));
     }
   }
   for(int v:old)a.owner[v]=m;
   if(u<0)return false;
   vector<int> path;for(int v=last;v!=first;v=q.par[v])path.push_back(v);
   vector<int> occupied;
   for(int v:path)if(v!=last && a.owner[v]>=0 && a.owner[v]!=m)occupied.push_back(v);
   for(int v:path)locked[v]=lseq;
   for(int v:occupied){
     if(a.owner[v]>=0 && !displace(v,a.owner[v],0,m))return false;
   }
   for(int v:old)a.owner[v]=-1;
   Edges e;e.reserve(a.trees[m]->edges.size()+path.size());
   for(auto edge:a.trees[m]->edges){
     if(edge.first==last){
       int prev=first;for(auto it=path.rbegin();it!=path.rend();++it){e.emplace_back(*it,prev);prev=*it;}
     }else if(a.owner[edge.first]==m)e.push_back(edge);
   }
   for(int v:old)a.owner[v]=m;
   replace(m,move(e));return true;
 }

int Worker::clearCorridor(int n,const vector<int>&path){
   if(!building && !a.trees[n] && cutClearRate && rnd(100)<cutClearRate){
     for(int v:path)if(a.owner[v]>=0 && pin[v]<0){
       int axis=rnd(3);
       for(int j=0;j<3 && a.owner[v]>=0;j++)
         cutWindow(v,6+rnd(7),(axis+j)%3,n);
       if(a.owner[v]>=0)break;
     }
   }
   if(!building && clearanceRate>0 && rnd(100)<clearanceRate){
     ++clearanceCalls;
     for(int v:path)if(a.owner[v]>=0 && a.owner[v]!=n){
       if(pin[v]>=0)return v;
       bool ok=false;
       for(int j=0;j<3 && !ok;j++)
         ok=solveBox(v,clearanceSide+rnd(5)+j*2,clearanceEffort,n);
       if(!ok)return v;
     }
     ++clearanceHits;return -1;
   }
   auto &wave=corridorWave,&owners=corridorOwners;wave.clear();owners.clear();++waveEpoch;
   for(int v:path)if(a.owner[v]>=0 && a.owner[v]!=n){
     int m=a.owner[v];if(pin[v]>=0)return v;
     waveMark[v]=waveEpoch;region[v]=-1;wave.push_back(v);
     if(find(owners.begin(),owners.end(),m)==owners.end())owners.push_back(m);
   }
   if(wave.empty())return -1;
   ++jointRuns;
   int start=0,range=2+rnd(max(2,radius-1));
   bool extended=!building && range>=6;
   for(int m:owners)waveSize[m]=0;
   for(int v:wave)++waveSize[a.owner[v]];
   if(extended)range=8+rnd(22);
   for(int d=0;d<range;d++){
     int end=wave.size();
     for(int j=start;j<end;j++){
       int v=wave[j],m=a.owner[v];
       for(int u:adj[v])if(u>=0 && a.owner[u]==m && pin[u]<0 && waveMark[u]!=waveEpoch &&
          (a.parent[u]==v || a.parent[v]==u) &&
          (!extended || waveSize[m]<max(3,int(a.trees[m]->edges.size())/2))){
         ++waveSize[m];waveMark[u]=waveEpoch;region[u]=-1;wave.push_back(u);
       }
     }
     start=end;
   }
   vector<Repair> patches;
   for(int m:owners){
     bool retained=false;
     // Follow live parent links from the driver, including after box edits.
     auto &pending=corridorPending;pending.assign(1,nets[m].root);
     while(!pending.empty()){
       int v=pending.back();pending.pop_back();
       int p=a.parent[v];
       for(int u:adj[v])if(u>=0 && a.owner[u]==m && a.parent[u]==v)pending.push_back(u);
       if(waveMark[v]!=waveEpoch){
         if(p>=0 && waveMark[p]==waveEpoch)patches[region[p]].tails.push_back(v);
         else if(p>=0)retained=true;
         continue;
       }
       int i;
       if(waveMark[p]!=waveEpoch){
         i=patches.size();patches.push_back({m,v,p,-1,px[p],px[p],py[p],py[p],{},{}});
       }else i=region[p];
       region[v]=i;auto &s=patches[i];
       if(locked[v]==lseq)s.witness=v;
       s.x0=min(s.x0,px[v]);s.x1=max(s.x1,px[v]);
       s.y0=min(s.y0,py[v]);s.y1=max(s.y1,py[v]);
     }
     if(!retained){
       for(int v:path)if(a.owner[v]==m)return v;
     }
   }
   bool cascading=secondOrder && !building && rng()%3!=0;
   auto &order=corridorOrder;order.resize(patches.size());iota(order.begin(),order.end(),0);
   shuffle(order.begin(),order.end(),rng);
   if(rnd(3))stable_sort(order.begin(),order.end(),[&](int i,int j){return a.load[patches[i].first]>a.load[patches[j].first];});
   if(cascading)for(int m:owners)save(m);
   guardEpoch++;for(int m:owners)guardNet[m]=guardEpoch;guardNet[n]=guardEpoch;guardOn=true;
   for(int v:wave)a.owner[v]=-1;
   int failed=-1;
   for(int i:order){
     auto &s=patches[i];
     sort(s.tails.begin(),s.tails.end(),[&](int i,int j){return a.load[i]>a.load[j];});
     for(int tail:s.tails){
       q.reset();q.push(s.head,-1,0,lower(s.head,tail));
       // Exit anchors keep all outside edges and cannot be reused as an
       // internal point of a different repair.
       for(auto [v,p]:s.edges)if(a.owner[v]==-2)q.push(v,-1,routeDepth[v],lower(v,tail));
       int u;
       while((u=q.pop())>=0 && u!=tail){
         for(int v:adj[u])if(v>=0 && q.closed[v]!=q.epoch && locked[v]!=lseq &&
            px[v]>=s.x0-radius && px[v]<=s.x1+radius &&
            py[v]>=s.y0-radius && py[v]<=s.y1+radius){
           int price=0;
           if(v!=tail){
             if(pin[v]>=0 || a.owner[v]==-2)continue;
             if(a.owner[v]>=0){
               int o=a.owner[v];
               if(!cascading || o==n || !a.interior(v) ||
                  find(owners.begin(),owners.end(),o)!=owners.end())continue;
               price=2+(4+estimate[v])*max(1,a.load[v])/max(1,a.load[tail]);
             }
           }
           q.push(v,u,q.d[u]+delay(u,v)+price,lower(v,tail));
         }
       }
       if(u<0){failed=s.witness;break;}
       Edges add;
       for(int v=tail;q.par[v]>=0;v=q.par[v]){
         add.emplace_back(v,q.par[v]);routeDepth[v]=q.d[v];
         locked[v]=lseq;
       }
       bool cleared=true;
       for(auto [v,p]:add)if(v!=tail && a.owner[v]>=0 && !displace(v,a.owner[v])){cleared=false;break;}
       if(!cleared){failed=s.witness;break;}
       for(auto [v,p]:add)if(v!=tail)a.owner[v]=-2;
       s.edges.insert(s.edges.end(),add.rbegin(),add.rend());
     }
     if(failed>=0)break;
   }
   guardOn=false;
   for(auto &s:patches)for(auto [v,p]:s.edges)if(a.owner[v]==-2)a.owner[v]=-1;
   if(failed>=0){for(int m:owners)for(auto [v,p]:a.trees[m]->edges)if(waveMark[v]==waveEpoch)a.owner[v]=m;return failed;}
   vector<Edges> replacements;
   for(int m:owners){
     Edges e;
     for(auto [v,p]:a.trees[m]->edges){
       if(waveMark[v]==waveEpoch){
         auto &s=patches[region[v]];
         if(v==s.first)e.insert(e.end(),s.edges.begin(),s.edges.end());
       }else if(p<0 || waveMark[p]!=waveEpoch)e.emplace_back(v,p);
     }
     replacements.push_back(move(e));
   }
   for(int m:owners){save(m);a.remove(m);}
   for(int i=0;i<(int)owners.size();i++)replace(owners[i],move(replacements[i]));
   ++jointClears;return -1;
 }

bool Worker::branch(int n,int target,bool cross,int retries,bool improve){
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
   int before=energy();
   vector<int> path;
   for(int trial=0;trial<retries;++trial){
     bool canCross=cross && (improve || trial+1<retries);
     if(!attachPath(n,target,weight,canCross,path))return false;
     ++lseq;for(int v:path)locked[v]=lseq;
     int failed=-1;
     for(int v:released)a.owner[v]=-1;
     // Displace in traversal order. Successful local edits are rolled back
     // together if this path later proves infeasible or too expensive.
     if(joint)failed=clearCorridor(n,path);
     else for(int v:path){
       int m=a.owner[v];if(m<0 || m==n)continue;
       if(!displace(v,m,recursive)){failed=v;break;}
     }
     if(failed>=0){
       rollback();if(!released.empty()){a.remove(n);a.put(n,old);}
       if(improve && !building && trial==0 && seconds()<groupDeadline &&
          rnd(100)<config.FALLBACK && pathGroup(n,path))return true;
       forbidCrossing(failed);continue;
     }
     Edges e;e.reserve(old->edges.size()+path.size());
     for(auto edge:old->edges)if(sub[edge.first]!=sseq && removed[edge.first]!=rseq)e.push_back(edge);
     for(size_t i=1;i<path.size();++i)e.emplace_back(path[i],path[i-1]);
     for(auto edge:old->edges)if(sub[edge.first]==sseq && edge.first!=target)e.push_back(edge);
     replace(n,move(e));
     if(improve && energy()>before+8*threshold){
       int costly=-1,loss=0;
       for(int m:modified)if(m!=n && original[m]){
         int delta=a.trees[m]->score-original[m]->score;
         if(delta>loss){loss=delta;costly=m;}
       }
       rollback();if(costly<0 || trial+1==retries)return false;
       int blocked=-1;
       for(int v:path)if(a.owner[v]==costly){blocked=v;break;}
       if(blocked<0)return false;
       forbidCrossing(blocked);continue;
     }
     return true;
   }
   return false;
 }

void Worker::evaluateShoves(){
   for(int n=0;n<N;++n)for(auto [v,p]:a.trees[n]->edges){
     if(!a.interior(v))continue;
     int k=a.kid[v],b=16;
     auto free=[&](int u){return u>=0 && a.owner[u]<0 && pin[u]<0;};
     if(k-v!=v-p){
       int alt=p+k-v;
       if(free(alt))b=max(0,delay(p,alt)+delay(alt,k)-delay(p,v)-delay(v,k));
     }
     for(int dir=0;dir<6;dir++){
       int mid=adj[v][dir],start=adj[p][dir],end=adj[k][dir];
       if(free(mid) && free(start) && free(end)){
         int inc=delay(p,start)+delay(start,mid)+delay(mid,end)+delay(end,k)-delay(p,v)-delay(v,k);
         b=min(b,max(0,inc));
       }
     }
     estimate[v]=b;
   }
 }

const Move moves::branch{[](Worker& w, const MoveTarget& t) {
    return w.branch(t.net, t.vertex, t.cross, t.branchEffort, true);
}};

} // namespace routing
