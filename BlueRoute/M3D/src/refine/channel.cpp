// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/refine/move.hpp"
#include "routing/core/geometry.hpp"
#include "routing/parallel/worker.hpp"
#include "routing/schedule/clock.hpp"
#include "routing/search/cut.hpp"

namespace routing {

bool Worker::channel(int center,int length,int nodes){
   ++channelCalls;
   if(slicePaths.empty() || W<2 || H<2)return false;
   const int axis=rnd(2),ds=axis?W:1,dr=axis?1:W,span=axis?H:W,across=axis?W:H;
   int len=min(span,gridLength(length)),xc=axis?py[center]:px[center],yc=axis?px[center]:py[center];
   int x0=clamp(xc-rnd(len),0,span-len),y0=clamp(yc-rnd(2),0,across-2),sites=2*L;
   int origin=x0*ds+y0*dr,all=(1<<sites)-1;
   auto global=[&](int x,int s){return origin+ds*x+dr*(s%2)+WH*(s/2);};
   vector<vector<SlicePiece>> slices(len);
   vector<int> cut(len+1),included(N),sliceOld(len);
   for(int x=0;x<len;x++){
     int seen=0;
     auto edge=[&](int p,int v){return p>=0 && a.owner[p]==a.owner[v] && (a.parent[p]==v || a.parent[v]==p);};
     for(int s=0;s<sites;s++){
       int v=global(x,s),n=a.owner[v];
       if(x>0 && n>=0 && edge(v-ds,v))cut[x]|=1<<s;
       if(n<0 || (seen&(1<<s)))continue;
       SlicePiece c{n,-1,-1,0,{0,0,0},{}};
       int todo=1<<s;seen|=todo;
       while(todo){
         int k=__builtin_ctz(todo);todo&=todo-1;
         int u=global(x,k);c.oldMask|=1<<k;included[n]++;
         int p=a.parent[u];
         bool entry=true;
         for(int j:{k^1,k-2,k+2})if(j>=0 && j<sites){
           int h=global(x,j);
           if(!edge(h,u))continue;
           if(a.parent[u]==h){entry=false;sliceOld[x]+=a.load[u]*delay(u,h);}
           if(!(seen&(1<<j))){todo|=1<<j;seen|=1<<j;}
         }
         auto side=[&](int h){return x>0 && h==u-ds?1:(x+1<len && h==u+ds?2:0);};
         if(entry){c.original=u;c.external=p;c.head={p<0?0:side(p),k,0};}
         if(terminal[u]==n)c.out.push_back({0,k,1});
         for(int h:adj[u])if(h>=0 && a.owner[h]==n && a.parent[h]==u){
           if(h==global(x,k^1) || abs(h-u)==WH)continue;
           int d=side(h);c.out.push_back({d,k,a.load[h]});
           if(d)sliceOld[x]+=a.load[h]*ld[k/2];
         }
       }
       slices[x].push_back(move(c));
     }
   }
   for(int n=0;n<N;n++)if(included[n] && included[n]==(int)a.trees[n]->edges.size())return false;
   // Enumerate permutations of three nearby tracks on each longitudinal cut.
   // Unselected crossings stay fixed. Inside each full-height slice every
   // participating component is jointly re-routed with exact vertex exclusions.
   int z=clamp(pz[center]+rnd(3)-1,0,L-1),r=yc-y0;
   int pivot=z*2+r,other=pivot^1;
   int adjZ=z==0?1:z==L-1?z-1:z+(rnd(2)?1:-1);
   if(L==1)return false;
   int third=adjZ*2+(rnd(2)?r:1-r);
   if(rnd(3)==0 && L>=3){
     int base=clamp(z-1,0,L-3);pivot=base*2+r;other=pivot+2;third=pivot+4;
   }
   array<int,3> slots{pivot,other,third};
   using Map=array<signed char,12>;
   vector<vector<Map>> cuts(len+1);
   for(int x=0;x<=len;x++){
     array<int,3> perm{0,1,2};
     do{
       Map m{};for(int k=0;k<sites;k++)m[k]=k;
       for(int k=0;k<3;k++)if(cut[x]&(1<<slots[k]))m[slots[k]]=slots[perm[k]];
       if(find(cuts[x].begin(),cuts[x].end(),m)==cuts[x].end())cuts[x].push_back(m);
     }while(next_permutation(perm.begin(),perm.end()));
   }
   constexpr int inf=100000000;
   auto solve=[&](int x,const Map &left,const Map &right,vector<MicroChoice>* result){
     auto &parts=slices[x];int num=parts.size(),reserved=0;
     auto loc=[&](Port p){return p.side==1?int(left[p.slot]):p.side==2?int(right[p.slot]):p.slot;};
     array<int,12> need{},allowed{},roots{},base{},used{};
     array<array<int,12>,12> weights{};
     for(int i=0;i<num;i++){
       auto &g=parts[i];roots[i]=loc(g.head);int mask=1<<roots[i];
       for(auto p:g.out){
         int t=loc(p);mask|=1<<t;weights[i][t]+=p.weight;
         if(p.side)base[i]+=p.weight*ld[t/2];
       }
       if(mask&reserved)return inf;
       need[i]=mask;reserved|=mask;
     }
     auto eval=[&](int i,int mask,int &u){
       auto &t=slicePaths[mask][roots[i]];int val=base[i];u=0;
       for(int bits=need[i];bits;bits&=bits-1){int k=__builtin_ctz(bits);
         if(!t.path[k])return inf;
         val+=weights[i][k]*t.d[k];u|=t.path[k];
       }
       return val;
     };
     array<int,12> cost{};int sum=0;
     for(int i=0;i<num;i++){
       allowed[i]=(all^reserved)|need[i];cost[i]=eval(i,allowed[i],used[i]);
       if(cost[i]>=inf)return inf;sum+=cost[i];
     }
     int best=inf,visits=0;
     auto dfs=[&](auto &&self,int val)->void{
       if(val>=best || ++visits>nodes)return;
       int a0=-1,b0=-1,clash=0,occupied=0;
       for(int i=0;i<num;i++){
         if(occupied&used[i]){
           b0=i;for(int j=0;j<i;j++)if(used[j]&used[i]){a0=j;clash=used[j]&used[i];break;}
           break;
         }
         occupied|=used[i];
       }
       if(b0<0){
         best=val;
         if(result){result->clear();for(int i=0;i<num;i++)result->push_back({allowed[i],roots[i],used[i],cost[i]});}
         return;
       }
       int bit=clash&-clash;
       for(int i:{a0,b0}){
         int old=cost[i],track=used[i];allowed[i]^=bit;
         cost[i]=eval(i,allowed[i],used[i]);
         if(cost[i]<inf)self(self,val-old+cost[i]);
         allowed[i]^=bit;cost[i]=old;used[i]=track;
       }
     };
     dfs(dfs,sum);return best;
   };
   vector<array<int,6>> best(len+1),prev(len+1);
   best[0].fill(inf);best[0][0]=0;
   int old=0;
   for(int x=0;x<len;x++){
     old+=sliceOld[x];best[x+1].fill(inf);
     for(int j=0;j<(int)cuts[x+1].size();j++)for(int i=0;i<(int)cuts[x].size();i++){
       if(best[x][i]>=best[x+1][j])continue;
       int delta=solve(x,cuts[x][i],cuts[x+1][j],nullptr);
       if(!i && !j)delta=min(delta,sliceOld[x]);
       if(best[x][i]+delta<best[x+1][j]){best[x+1][j]=best[x][i]+delta;prev[x+1][j]=i;}
     }
   }
   if(best[len][0]>=old)return false;
   vector<int> selected(len+1);
   for(int x=len;x>0;x--)selected[x-1]=prev[x][selected[x]];
   vector<Edges> subtrees;vector<int> roots,owners;
   for(int x=0;x<len;x++){
     int i=selected[x],j=selected[x+1];
     vector<MicroChoice> trace;
     int cost=solve(x,cuts[x][i],cuts[x+1][j],&trace);
     if(!i && !j && cost>=sliceOld[x])continue;
     for(int k=0;k<(int)trace.size();k++){
       auto &g=slices[x][k];auto c=trace[k];
       auto &tree=slicePaths[c.allowed][c.root];int root=global(x,c.root);
       int parent=(g.head.side?root+(g.external-g.original):g.external);
       bool moved=c.used!=g.oldMask || root!=g.original || parent!=a.parent[g.original];
       Edges e{{root,parent}};
       int emitted=1<<c.root;
       for(size_t t=0;t<e.size();t++){
         int p=e[t].first;
         for(int bits=c.used&~emitted;bits;bits&=bits-1){
           int h=__builtin_ctz(bits);
           if(global(x,tree.parent[h])==p){
             int v=global(x,h);e.emplace_back(v,p);emitted|=1<<h;moved|=a.parent[v]!=p;
           }
         }
       }
       if(!moved)continue;
       int idx=subtrees.size();subtrees.push_back(move(e));roots.push_back(g.original);
       for(int bits=g.oldMask;bits;bits&=bits-1)segmentId[global(x,__builtin_ctz(bits))]=idx;
       if(find(owners.begin(),owners.end(),g.net)==owners.end())owners.push_back(g.net);
     }
   }
   vector<Edges> trees;
   for(int n:owners){
     Edges e;
     for(auto [v,p]:a.trees[n]->edges){
       int i=segmentId[v];
       if(i<0)e.emplace_back(v,p);
       else if(roots[i]==v)e.insert(e.end(),subtrees[i].begin(),subtrees[i].end());
       segmentId[v]=-1;
     }
     trees.push_back(move(e));
   }
   if(!validPatch(owners,trees,best[len][0]-old))return false;
   int before=a.score;
   for(int n:owners){save(n);a.remove(n);}
   for(size_t i=0;i<owners.size();i++)replace(owners[i],move(trees[i]));
   if(a.score!=before+best[len][0]-old)abort();
   ++channelWins;channelGain+=before-a.score;return true;
 }

const Move moves::channel{[](Worker& w, const MoveTarget& t) {
    return w.channel(w.pickAnchor(t.net,t.vertex,10), 5+w.rnd(config.LENGTH), config.MICRONODES);
}};

} // namespace routing
