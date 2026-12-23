// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/refine/move.hpp"
#include "routing/config/config.hpp"
#include "routing/core/geometry.hpp"
#include "routing/parallel/worker.hpp"

namespace routing {

bool Worker::pairSearch(int n,int center){
   ++pairCalls;
   if(center<0)center=nets[n].sink[rnd(nets[n].sink.size())];
   if(a.owner[center]!=n || a.parent[center]<0)return false;
   vector<Segment> s;
   auto add=[&](int m,int v,int span,bool primary){
     for(auto &g:s)if(g.net==m)return;
     int tail=v,head=a.parent[v];
     if(head<0 || (!primary && !a.interior(v)))return;
     for(int i=0;i<span && a.interior(tail);i++)tail=a.kid[tail];
     for(int i=0;i<span && a.interior(head);i++)head=a.parent[head];
     if(!primary && a.parent[head]<0 && a.child[tail]==0 && a.child[head]==1){
       // Keep a collar on one side of even a very short two-pin net.
       if(head!=a.parent[v])head=a.kid[head];
       else if(tail!=v)tail=a.parent[tail];else return;
     }
     if(head==tail || a.parent[tail]==head || !a.load[tail])return;
     Segment g{m,head,tail,a.load[tail],a.depth[tail]-a.depth[head],{},{}};
     for(int u=a.parent[tail];u!=head;u=a.parent[u])g.inside.push_back(u);
     s.push_back(move(g));
   };
   add(n,center,8+rnd(39),true);if(s.empty())return false;
   for(int u:s[0].inside)a.owner[u]=-1;
   int head=s[0].head,tail=s[0].tail;
   q.reset();q.push(head,-1,0,4*lower(head,tail));int u;
   int soft=1+rnd(9);
   while((u=q.pop())>=0 && u!=tail){
     for(int v:adj[u]){
       if(v<0 || q.closed[v]==q.epoch)continue;
       int price=0;
       if(v!=tail){
         if(pin[v]>=0 || a.owner[v]==n)continue;
         if(a.owner[v]>=0){
           if(!a.interior(v))continue;
           price=soft*(1+estimate[v]/3)*a.load[v]/s[0].weight;
         }
       }
       q.push(v,u,q.d[u]+4*delay(u,v)+price,4*lower(v,tail));
     }
   }
   int maxSegments=2+rnd(4);
   if(u>=0){
     vector<int> crossed;
     for(u=tail;u!=head;u=q.par[u])if(a.owner[u]>=0 && a.owner[u]!=n)crossed.push_back(u);
     shuffle(crossed.begin(),crossed.end(),rng);
     for(int v:crossed)if((int)s.size()<maxSegments)add(a.owner[v],v,4+rnd(17),false);
   }
   for(int k=0;k<18 && (int)s.size()<maxSegments;k++){
     int v=s[0].inside[rnd(s[0].inside.size())],u=adj[v][rnd(6)];
     if(u>=0 && a.owner[u]>=0 && a.owner[u]!=n)add(a.owner[u],u,4+rnd(17),false);
   }
   int originalCost=0,x0=W,x1=0,y0=H,y1=0;
   for(auto &g:s){
     originalCost+=g.cost*g.weight;
     for(int v:g.inside){
       a.owner[v]=-1;x0=min(x0,px[v]);x1=max(x1,px[v]);y0=min(y0,py[v]);y1=max(y1,py[v]);
     }
   }
   int margin=3+rnd(7);
   {long pr=0;for(auto &g:s)for(int v:g.inside)pr+=ld[pz[v]]-ld[L/2];margin+=normExtra(pr);}
   auto shortest=[&](int i,const vector<pair<int,int>>& bans,int cap){
     auto &g=s[i];++bseq;
     for(auto [j,v]:bans)if(j==i)denied[v]=bseq;
     q.reset();q.push(g.head,-1,0,lower(g.head,g.tail));
     int u;
     while((u=q.pop())>=0 && u!=g.tail){
       if(q.lo>cap){u=-1;break;}
       for(int k=0;k<6;k++){
         int j=k+rotation;if(j>=6)j-=6;int v=adj[u][j];
         if(v<0 || q.closed[v]==q.epoch || denied[v]==bseq)continue;
         if(v!=g.tail && (a.owner[v]>=0 || pin[v]>=0 ||
            px[v]<x0-margin || px[v]>x1+margin || py[v]<y0-margin || py[v]>y1+margin))continue;
         q.push(v,u,q.d[u]+delay(u,v),lower(v,g.tail));
       }
     }
     shared_ptr<JointPath> p;
     if(u>=0 && q.d[u]<=cap){
       p=make_shared<JointPath>();p->cost=q.d[u];
       for(u=q.par[u];u!=g.head;u=q.par[u])p->inside.push_back(u);
     }
     return p;
   };
   Choice initial;initial.cost=0;bool ok=true;
   for(int i=0;i<(int)s.size();i++){
     auto p=shortest(i,{},s[i].cost);if(!p){ok=false;break;}
     initial.cost+=p->cost*s[i].weight;initial.routes.push_back(move(p));
   }
   vector<Choice> open;
   int ceiling=originalCost+min(0,threshold);
   if(ok && initial.cost<=ceiling)open.push_back(move(initial));
   Choice solution;int visits=config.CBSNODES;
   for(int step=0;step<visits && !open.empty();step++){
     ++searchNodes;
     auto iter=min_element(open.begin(),open.end(),[](auto &a,auto &b){return a.cost<b.cost;});
     Choice c=move(*iter);*iter=move(open.back());open.pop_back();
     ++useEpoch;int left=-1,right=-1,clash=-1;
     for(int i=0;i<(int)s.size() && clash<0;i++)for(int v:c.routes[i]->inside){
       if(useStamp[v]==useEpoch){left=usedBy[v];right=i;clash=v;break;}
       useStamp[v]=useEpoch;usedBy[v]=i;
     }
     if(clash<0){solution=move(c);break;}
     for(int i:{left,right}){
       Choice next=c;next.bans.emplace_back(i,clash);
       int fixed=c.cost-c.routes[i]->cost*s[i].weight;
       auto path=shortest(i,next.bans,(ceiling-fixed)/s[i].weight);
       if(path){next.cost=fixed+path->cost*s[i].weight;next.routes[i]=move(path);open.push_back(move(next));}
     }
   }
   for(auto &g:s)for(int v:g.inside)a.owner[v]=g.net;
   if(solution.routes.empty())return false;
   vector<Edges> trees;
   for(int i=0;i<(int)s.size();i++){
     auto &g=s[i];for(int v:g.inside)a.owner[v]=-1;
     Edges e;
     for(auto [v,p]:a.trees[g.net]->edges){
       if(v==g.tail){
         int prev=g.head;auto &path=solution.routes[i]->inside;
         for(auto it=path.rbegin();it!=path.rend();it++){e.emplace_back(*it,prev);prev=*it;}
         e.emplace_back(v,prev);
       }else if(a.owner[v]==g.net)e.emplace_back(v,p);
     }
     trees.push_back(move(e));for(int v:g.inside)a.owner[v]=g.net;
   }
   for(auto &g:s){save(g.net);a.remove(g.net);}
   for(int i=0;i<(int)s.size();i++)replace(s[i].net,move(trees[i]));
   ++pairWins;return true;
 }

bool Worker::relayer(int n){
   if(L>6)return false;++layerTries;
   vector<Stack> col;
   auto old=a.trees[n];int before=energy(),root=nets[n].root;
   for(auto [v,p]:old->edges){
     int i,z=pz[v],xy=v%WH;
     if(p>=0 && p%WH==xy){
       i=stackOf[p];col[i].oldLo=min(col[i].oldLo,z);col[i].oldHi=max(col[i].oldHi,z);
     }else{
       i=col.size();int parent=p<0?-1:stackOf[p];
       col.push_back({xy,parent,z,z,0,L-1,z,{},{},{}});
       if(p>=0)col[parent].arcs.push_back({i,a.load[v],int(py[p]!=py[v]),{}});
     }
     stackOf[v]=i;if(terminal[v]==n)col[i].sinks.push_back(z);
   }
   // A tree may visit a column more than once. Separate its subtrees at
   // that coordinate while leaving all positions of the old tree feasible.
   vector<int> previous(col.size(),-1);
   for(int i=0;i<(int)col.size();i++){
     auto &c=col[i];previous[i]=lastStack[c.xy];lastStack[c.xy]=i;
     for(int j=previous[i];j>=0;j=previous[j]){
       auto &other=col[j];auto &lower=c.oldLo<other.oldLo?c:other;
       auto &upper=c.oldLo<other.oldLo?other:c;
       int mid=(lower.oldHi+upper.oldLo)/2;
       lower.maxZ=min(lower.maxZ,mid);upper.minZ=max(upper.minZ,mid+1);
     }
   }
   for(auto &c:col)lastStack[c.xy]=-1;
   int scale=1+rnd(10),wrongWay=rnd(9),extraVia=rnd(7),inf=10000000;
   if(rnd(5)==0)scale=1000;
   save(n);a.remove(n);++bseq;
   for(int attempt=0;attempt<5;attempt++){
     for(int i=col.size()-1;i>=0;i--){
       auto &c=col[i];int prefix[7]{};
       for(int k=0;k<L;k++){
         int v=c.xy+k*WH,m=a.owner[v],price=0;
         if((pin[v]>=0 && pin[v]!=n) || denied[v]==bseq || k<c.minZ || k>c.maxZ)price=inf;
         else if(m>=0)price=scale*(1+estimate[v]/3+(!a.interior(v)?6:0))*max(1,a.load[v]);
         prefix[k+1]=prefix[k]+price;
       }
       for(int z=0;z<L;z++){
         int lo=z,hi=z,value=0;
         for(int k:c.sinks){lo=min(lo,k);hi=max(hi,k);value+=(8*via+extraVia)*abs(k-z);}
         value+=prefix[hi+1]-prefix[lo];if(value>=inf){c.cost[z]=inf;continue;}
         for(auto &arc:c.arcs){
           int best=inf,layer=z;
           for(int k=c.minZ;k<=c.maxZ;k++){
             int child=col[arc.dest].cost[k];if(child>=best)continue;
             int range=prefix[max(k,hi)+1]-prefix[min(k,lo)]-(prefix[hi+1]-prefix[lo]);
             int candidate=child+range+arc.weight*(8*ld[k]+(8*via+extraVia)*abs(z-k))
               +wrongWay*((k+phase)%2!=arc.dir);
             if(candidate<best){best=candidate;layer=k;}
           }
           arc.choice[z]=layer;value+=best;
           if(value>=inf)break;
         }
         c.cost[z]=min(value,inf);
       }
     }
     if(col[0].cost[pz[root]]>=inf)break;
     Edges e;vector<int> path;col[0].in=pz[root];
     for(auto &c:col){
       int z=c.in,lo=z,hi=z;
       for(int k:c.sinks){lo=min(lo,k);hi=max(hi,k);}
       for(auto &arc:c.arcs){
         int k=arc.choice[z];col[arc.dest].in=k;lo=min(lo,k);hi=max(hi,k);
       }
       int v=z*WH+c.xy;
       e.emplace_back(v,c.up<0?-1:col[c.up].xy+z*WH);
       for(int k=z-1;k>=lo;k--)e.emplace_back(c.xy+k*WH,c.xy+(k+1)*WH);
       for(int k=z+1;k<=hi;k++)e.emplace_back(c.xy+k*WH,c.xy+(k-1)*WH);
     }
     ++lseq;for(auto [v,p]:e){locked[v]=lseq;path.push_back(v);}
     active=n;int failed=clearCorridor(n,path);
     if(failed<0){
       replace(n,move(e));
       if(energy()<=before+8*threshold){++layerWins;return true;}
       int high=0,m=-1;
       for(int k:modified)if(k!=n && a.trees[k]->score-original[k]->score>high){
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

const Move moves::pair{[](Worker& w, const MoveTarget& t) {
    return w.pairSearch(t.net, t.vertex);
}};

const Move moves::bundle{[](Worker& w, const MoveTarget& t) {
    return w.bundle(t.net);
}};

} // namespace routing
