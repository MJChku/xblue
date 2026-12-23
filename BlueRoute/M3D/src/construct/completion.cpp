// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/config/config.hpp"
#include "routing/core/geometry.hpp"
#include "routing/core/math.hpp"
#include "routing/parallel/worker.hpp"
#include "routing/refine/compaction.hpp"
#include "routing/refine/exchange_policy.hpp"
#include "routing/schedule/clock.hpp"
#include "routing/search/cut.hpp"

namespace routing {

bool Worker::assignLayers(int n,const Edges &path,int pad,int allowedIncrease){
   ++columnEpoch;
   vector<int> cells,owners;
   vector<int> insideCount(N);
   vector<int> centers=promoteSlice;
   if(centers.empty())for(auto [v,p]:path)if(a.owner[v]>=0)centers.push_back(v);
   for(int v:centers){
     for(int y=max(0,py[v]-pad);y<=min(H-1,py[v]+pad);++y)
       for(int x=max(0,px[v]-pad);x<=min(W-1,px[v]+pad);++x){
         int xy=y*W+x;if(columnStamp[xy]==columnEpoch)continue;
         columnStamp[xy]=columnEpoch;cells.push_back(xy);
         for(int z=0;z<L;z++){int m=a.owner[xy+z*WH];if(m>=0 && !insideCount[m]++)owners.push_back(m);}
       }
   }
   if(cells.empty()){replace(n,path);return true;}
   if(cells.size()>size_t(config.CELLS))return false;
   vector<ColumnPiece> pieces;
   vector<int> position,weight,preferred;
   vector<vector<int>> columns(cells.size());
   for(size_t k=0;k<cells.size();k++)pieceStamp[cells[k]]=k;
   auto inside=[&](int v){return v>=0 && columnStamp[v%WH]==columnEpoch;};
   auto insert=[&](int m,const Edges &e,bool moving){
     auto &index=moving?activePiece:foreignPiece;
     bool flexible=moving || insideCount[m]<(int)e.size();
     for(auto [v,p]:e){
       bool iv=inside(v),ip=inside(p);
       if(!iv && !ip)continue;
       int xy=v%WH,z=pz[v],load=moving?1:a.load[v];
       if(p<0 || p%WH!=xy){
         int port=-1-z;
         if(iv && ip && flexible){port=position.size();position.push_back(z);weight.push_back(load);preferred.push_back(moving?promotePort[v]:-1);}
         if(ip)pieces[index[p]].exits.emplace_back(port,load);
         if(iv){
           int id=pieces.size();index[v]=id;
           columns[pieceStamp[xy]].push_back(id);
           pieces.push_back({m,xy,v,p,port,z,z,{},{}});
         }
       }else if(iv){
         index[v]=index[p];auto &g=pieces[index[v]];
         g.lo=min(g.lo,z);g.hi=max(g.hi,z);
       }
       if(iv && terminal[v]==m)pieces[index[v]].exits.emplace_back(-1-z,1);
     }
   };
   for(int m:owners)insert(m,a.trees[m]->edges,false);
   insert(n,path,true);
   for(auto &g:pieces){
     g.ports.push_back(g.input);
     for(auto [p,w]:g.exits)if(find(g.ports.begin(),g.ports.end(),p)==g.ports.end())g.ports.push_back(p);
     for(int k:{g.lo,g.hi}){
       bool end=false;
       for(int t:g.ports)if((t<0?-1-t:position[t])==k)end=true;
       if(!end){g.ports.push_back(-1-k);g.exits.emplace_back(-1-k,0);}
     }
   }
   vector<pair<int,int>> fixedOrder,uncertain;
   for(auto &ids:columns){
     sort(ids.begin(),ids.end(),[&](int i,int j){return pieces[i].lo<pieces[j].lo;});
     int last=-1,mine=-1;
     for(int id:ids){
       if(pieces[id].net==n){if(mine>=0)return false;mine=id;}
       else{if(last>=0)fixedOrder.emplace_back(last,id);last=id;}
     }
     if(mine<0)continue;
     int wantedLo=L,wantedHi=-1;
     for(int t:pieces[mine].ports){
       int z=t<0?-1-t:(preferred[t]>=0?preferred[t]:position[t]);
       wantedLo=min(wantedLo,z);wantedHi=max(wantedHi,z);
     }
     for(int id:ids)if(id!=mine){
       if(wantedHi<pieces[id].lo)fixedOrder.emplace_back(mine,id);
       else if(pieces[id].hi<wantedLo)fixedOrder.emplace_back(id,mine);
       else uncertain.emplace_back(mine,id);
     }
   }
   auto val=[](int v,const vector<int>&pos){return v<0?-1-v:pos[v];};
   auto cost=[&](const vector<int>&pos){
     int result=0;
     for(size_t i=0;i<pos.size();i++)result+=weight[i]*ld[pos[i]];
     for(auto &g:pieces)for(auto [t,w]:g.exits)result+=via*w*abs(val(g.input,pos)-val(t,pos));
     return result;
   };
   const int impossible=100000000;
   int baseline=cost(position),best=allowedIncrease;
   vector<int> chosen;
   int nodes=config.LAYERNODES;
   auto search=[&](auto &&self)->void{
     if(nodes--<=0)return;
     vector<int> low(position.size()),high(position.size(),L-1);
     for(size_t i=0;i<preferred.size();i++)if(preferred[i]>=0)low[i]=high[i]=preferred[i];
     vector<pair<int,int>> order;
     for(auto [i,j]:fixedOrder)for(int u:pieces[i].ports)for(int v:pieces[j].ports){
       if(u<0 && v<0){if(-1-u>=-1-v)return;}
       else if(u<0)low[v]=max(low[v],-u);
       else if(v<0)high[u]=min(high[u],-2-v);
       else order.emplace_back(u,v);
     }
     for(int pass=0;pass<=L;pass++){
       bool changed=false;
       for(auto [u,v]:order){
         if(low[v]<=low[u]){low[v]=low[u]+1;changed=true;}
         if(high[u]>=high[v]){high[u]=high[v]-1;changed=true;}
         if(high[v]<low[v] || high[u]<low[u])return;
       }
       if(!changed)break;
       if(pass==L)return;
     }
     vector<int> first(position.size());int variables=2;
     for(size_t i=0;i<position.size();i++){
       if(low[i]>high[i])return;first[i]=variables;variables+=high[i]-low[i];
     }
     CutGraph graph(variables);
     auto node=[&](int v,int k){
       if(v<0)return k<=-1-v?0:1;
       if(k<=low[v])return 0;if(k>high[v])return 1;
       return first[v]+k-low[v]-1;
     };
     for(size_t i=0;i<position.size();i++)for(int k=low[i]+1;k<=high[i];++k){
       int u=node(i,k);if(k>low[i]+1)graph.edge(u,u-1,impossible);
       int diff=weight[i]*(ld[k]-ld[k-1]);
       if(diff>0)graph.edge(u,1,diff);else if(diff<0)graph.edge(0,u,-diff);
     }
     for(auto [u,v]:order)for(int k=low[u]+1;k<=high[u];k++)graph.edge(node(u,k),node(v,k+1),impossible);
     for(auto &g:pieces)for(auto [t,w]:g.exits)if(w && t!=g.input)for(int k=1;k<L;k++){
       int u=node(g.input,k),v=node(t,k);
       if(u!=v && (u>=2 || v>=2))graph.edge(u,v,via*w,via*w);
     }
     graph.solve();vector<int> pos=low;
     for(size_t i=0;i<position.size();i++)while(pos[i]<high[i] && graph.level[node(i,pos[i]+1)]>=0)++pos[i];
     int delta=cost(pos)-baseline;
     if(delta>=best)return;
     auto interval=[&](int id){
       int lo=L,hi=-1;for(int t:pieces[id].ports){int z=val(t,pos);lo=min(lo,z);hi=max(hi,z);}
       return make_pair(lo,hi);
     };
     vector<pair<int,int>> clashes;
     for(auto [i,j]:uncertain){
       auto [a,b]=interval(i);auto [c,d]=interval(j);
       if(b>=c && d>=a)clashes.push_back(a+b<c+d?make_pair(i,j):make_pair(j,i));
     }
     if(clashes.empty()){best=delta;chosen=move(pos);return;}
     size_t keep=fixedOrder.size();
     if(clashes.size()>1 && nodes>3){
       fixedOrder.insert(fixedOrder.end(),clashes.begin(),clashes.end());
       self(self);fixedOrder.resize(keep);
     }
     auto [i,j]=clashes[rnd(clashes.size())];
     for(int k=0;k<2;k++){fixedOrder.emplace_back(i,j);self(self);fixedOrder.resize(keep);swap(i,j);}
   };
   search(search);
   if(best==allowedIncrease)return false;
   vector<int> changed(pieces.size()),used(N);
   for(size_t i=0;i<pieces.size();i++){
     auto &g=pieces[i];
     for(int t:g.ports)if(val(t,chosen)!=val(t,position)){changed[i]=1;used[g.net]=1;break;}
   }
   vector<pair<int,Edges>> replacements;
   auto materialize=[&](int m,const Edges &old,bool moving){
     auto &index=moving?activePiece:foreignPiece;Edges e;
     for(auto [v,p]:old){
       if(!inside(v) || !changed[index[v]]){e.emplace_back(v,p);continue;}
       auto &g=pieces[index[v]];if(g.entry!=v)continue;
       int at=val(g.input,chosen),lo=at,hi=at;
       for(int t:g.ports){int z=val(t,chosen);lo=min(lo,z);hi=max(hi,z);}
       int entry=g.xy+at*WH;
       e.emplace_back(entry,p<0?-1:p+(at-pz[v])*WH);
       for(int z=at;z>lo;--z)e.emplace_back(g.xy+(z-1)*WH,g.xy+z*WH);
       for(int z=at;z<hi;++z)e.emplace_back(g.xy+(z+1)*WH,g.xy+z*WH);
     }
     replacements.emplace_back(m,move(e));
   };
   for(int m:owners)if(used[m])materialize(m,a.trees[m]->edges,false);
   materialize(n,path,true);
   for(auto &it:replacements){save(it.first);a.remove(it.first);}
   for(auto &it:replacements)replace(it.first,move(it.second));
   return true;
 }

bool Worker::finishSkeleton(int id,double limit){
   joint=0;
   vector<int> order(N);iota(order.begin(),order.end(),0);
   vector<double> rank(N);
   for(int n:order){
     const auto &net=nets[n];
     int far=0;for(int t:net.sink)far=max(far,lower(net.root,t));
     double noise=.8+.4*rnd(1000)/1000.;
     double importance=routePow(net.sink.size(),.55+.23*(id%6));
     rank[n]=noise*routePow(far,((id/2)%5-1)*.23)/importance;

   }
   for(int n:order)rank[n]*=promotion[n];
   sort(order.begin(),order.end(),[&](int i,int j){return rank[i]<rank[j];});
   vector<pair<int,int>> todo;
   phase=id%2;wrong=18+8*(id%6);share=4+id%4;shove=96;radius=5;
   pressure=2+id%6*3;wire=4+id%5*6;viaExtra=10+id%5*12;
   surface=16+id%4*16;access=(id%5)*5;
   for(int z=0;z<L;z++)dirPlan[z]=(z+phase)%2;
   if(id%5<2){dirPlan[1]=dirPlan[2];dirPlan[L-2]=dirPlan[L-3];}
   if(id>=48){
      wrong=22+rnd(100); wire=rnd(48); surface=12+rnd(100);
      viaExtra=12+rnd(130); pressure=rnd(25);share=2+rnd(5);
      if(rnd(2)){dirPlan[1]=dirPlan[2];dirPlan[L-2]=dirPlan[L-3];}
   }
   surface=56+16*(id%4);
   prepareGuide();
   if(config.STAGES){
     struct Job {double rank;int n,t,weight;};
     vector<Job> jobs;
     double stride=.65+1.4*rnd(100)/100., exponent=.45+.65*rnd(100)/100.;
     for(int n:order){
       auto &net=nets[n];vector<int> pending=net.sink,backbone{net.root};
       // Estimate an attachment from the reserved tree, including its depth.
       // Components of the existing skeleton are available immediately.
       backbone.clear();
       for(auto [v,p]:a.trees[n]->edges)if(p<0 || !a.child[v] || a.child[v]>1)backbone.push_back(v);
       pending.erase(remove_if(pending.begin(),pending.end(),[&](int t){return a.owner[t]==n;}),pending.end());
       int index=0;
       while(!pending.empty()){
         int pick=0;double high=-1,load=1;
         for(int j=0;j<(int)pending.size();j++){
           int t=pending[j],anchor=net.root,best=10000000;
           for(int b:backbone)if(lower(b,t)<best){anchor=b;best=lower(b,t);}
           double sharing=1;
           for(int other:pending)if(other!=t){
             int common=lower(anchor,t)+lower(anchor,other)-lower(other,t);
             sharing+=max(0,common)/double(2*max(1,best));
           }
           double val=routePow(sharing,1.4)*routePow(best+1,id%2?.18:-.4)*(.91+.18*rnd(100)/100.);
           if(val>high){high=val;pick=j;load=sharing;}
         }
         int t=pending[pick];
         double key=rank[n]*(1+stride*index)*routePow(net.sink.size()/load,exponent);
         jobs.push_back({key,n,t,1});backbone.push_back(t);
         pending.erase(pending.begin()+pick);index++;
       }
     }
     stable_sort(jobs.begin(),jobs.end(),[](const Job &a,const Job &b){return a.rank<b.rank;});
     for(auto j:jobs){
       if(a.owner[j.t]==j.n)continue;importance=j.weight;
       auto retained=corridorEnabled?a.trees[j.n]:Ptr{};
       if(branch(j.n,j.t,id%3!=0,id%3!=0?4:1,false)){
         forget();if(corridorEnabled)pullFreshBranch(*this,a,j.n,j.t,limit,retained);
       }
       else if(terminal[j.t]==j.n)todo.emplace_back(j.n,j.t);
       if(seconds()>limit)return false;
     }
     importance=1;
   }else
   for(int n:order){
     if(id%7==6)for(auto g:plans[n]){
       int v=waypoint(n,g);if(v<0 || a.owner[v]==n)continue;
       importance=g.weight;
       if(branch(n,v,id%3!=0,3,false))forget();
     }
     importance=1;
     vector<int> s=nets[n].sink;
     sort(s.begin(),s.end(),[&](int i,int j){return lower(i,nets[n].root)>lower(j,nets[n].root);});
     if(id%3==1)reverse(s.begin(),s.end());
     for(int t:s){
       if(a.owner[t]==n)continue;
       auto retained=corridorEnabled?a.trees[n]:Ptr{};
       if(!branch(n,t,id%3!=0,id%3!=0?4:1,false))todo.emplace_back(n,t);
       else{forget();if(corridorEnabled)pullFreshBranch(*this,a,n,t,limit,retained);}
     }
     if(seconds()>limit)return false;
   }
   for(int round=0;round<4 && !todo.empty();++round){
     vector<pair<int,int>> still;
     joint=round!=0;
     if(round>=1)building=false;
     for(auto [n,t]:todo){
       if(a.owner[t]==n)continue;
       shove=16+round*10;radius=5+round*2;
       if(!branch(n,t,true,16,false))still.emplace_back(n,t);else forget();
       if(seconds()>limit)return false;
     }
     todo=move(still);
   }
   if(config.DETAIL && !todo.empty())fprintf(stderr,"incomplete %d %zu score %d\n",id,todo.size(),a.score);
   for(int n:order){prune(n);forget();}
   for(auto [n,t]:todo)promotion[n]*=.17;
   joint=0;building=false;return todo.empty();
 }

} // namespace routing
