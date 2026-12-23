// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/config/config.hpp"
#include "routing/core/geometry.hpp"
#include "routing/parallel/worker.hpp"

namespace routing {

void Worker::makeWitnesses(){
   ++makeCalls;originalMap=a.trees;sections.clear();detours.clear();clearing.clear();clearing.resize(V);
   int maxExtra=config.MOVEEXTRA;
   for(int n=0;n<N;n++){
     auto old=a.trees[n];
     for(auto [v,p]:old->edges)if(p>=0 && !a.interior(p)){
       vector<int> chain{p,v};while(a.interior(chain.back()))chain.push_back(a.kid[chain.back()]);
       int begin=0;
       while(begin+2<int(chain.size())){
         int end=min(int(chain.size())-1,begin+4+rnd(13));
         if(end-begin<2 || 3*(end-begin)>2*int(old->edges.size()))break;
         vector<int> orig(chain.begin()+begin,chain.begin()+end+1);begin=end;
         int seg=sections.size(),load=a.load[orig.back()],base=0;
         if(!load)continue;
         sections.push_back({n,orig});++markOld;
         for(int i=0;i<int(orig.size());i++){inOld[orig[i]]=markOld;if(i)base+=delay(orig[i-1],orig[i]);}
         auto admit=[&](vector<int> route){
           vector<int> simple;
           for(int h:route){
             if(h<0 || h>=V || (a.owner[h]>=0 && inOld[h]!=markOld) || (pin[h]>=0 && inOld[h]!=markOld))return;
             auto it=find(simple.begin(),simple.end(),h);if(it!=simple.end())simple.erase(it+1,simple.end());else simple.push_back(h);
           }
           if(simple.size()<2 || simple.front()!=orig.front() || simple.back()!=orig.back())return;
           int length=0;++markNew;
           for(int i=0;i<int(simple.size());i++){
             int h=simple[i];inNew[h]=markNew;
             if(i){int old=simple[i-1];if(abs(px[h]-px[old])+abs(py[h]-py[old])+abs(pz[h]-pz[old])!=1)return;
               length+=delay(h,old);}
           }
           int delta=load*(length-base);if(delta>maxExtra)return;
           vector<int> freed;for(int h:orig)if(inNew[h]!=markNew)freed.push_back(h);
           if(freed.empty())return;
           int index=detours.size();for(int h:freed)clearing[h].push_back(index);
           detours.push_back({seg,delta,move(simple),move(freed)});
         };
         for(int k=0;k<6;k++){
           vector<int> route{orig.front()};bool ok=true;
           for(int h:orig){int w=adj[h][k];if(w<0){ok=false;break;}route.push_back(w);}
           if(ok){route.push_back(orig.back());admit(move(route));}
         }
         array<int,3> axes{0,1,2};int r=orig.front(),t=orig.back();
         do{
           int h=r;vector<int> route{r};
           auto advance=[&](int axis,int steps){
             int now=axis==0?px[h]:axis==1?py[h]:pz[h],goal=axis==0?px[t]:axis==1?py[t]:pz[t];
             for(int j=0;j<min(steps,abs(now-goal));j++){h=adj[h][2*axis+(goal>now)];route.push_back(h);}
           };
           for(int axis:axes)advance(axis,V);admit(route);
           h=r;route={r};advance(axes[0],1+rnd(5));advance(axes[1],V);advance(axes[2],V);advance(axes[0],V);admit(move(route));
         }while(next_permutation(axes.begin(),axes.end()));
       }
     }
   }
   for(auto &v:clearing)if(!v.empty()){
     ++freedCells;sort(v.begin(),v.end(),[&](int i,int j){return detours[i].delta<detours[j].delta;});
   }
 }

bool Worker::useWitnesses(int n){
   auto old=a.trees[n];int root=nets[n].root,t=-1,worst=-1;
   for(int leaf:nets[n].sink)if(!a.child[leaf]){
     int excess=a.depth[leaf]-lower(root,leaf)+rnd(25);
     if(excess>worst){worst=excess;t=leaf;}
   }
   if(t<0 || a.depth[t]<=lower(root,t)+3)return false;
   int cap=a.depth[t],v=t;
   ++markOld;
   do{inOld[v]=markOld;v=a.parent[v];}while(v>=0 && a.interior(v));
   // Anchor the remaining branches and start the search from any one of
   // their cells at its existing arrival time. Reusing a trunk is free
   // in footprint even though its physical delay is charged to the sink.
   Edges kept;q.reset();int u,rot=rnd(6),fee=rnd(5),rent=rnd(3);
   for(auto edge:old->edges)if(inOld[edge.first]!=markOld){
     kept.push_back(edge);int h=edge.first;
     if(a.depth[h]+lower(h,t)<cap)q.push(h,-1,4*a.depth[h],4*lower(h,t));
   }
   while((u=q.pop())>=0 && u!=t){
     if(q.d[u]+4*lower(u,t)>=4*cap)return false;
     for(int j=0;j<6;j++){
       int k=(rot+j)%6,v=rotatedSteps[u][j+rot].to;if(v<0 || q.closed[v]==q.epoch || (pin[v]>=0 && pin[v]!=n))continue;
       int m=a.owner[v];if(m==n && inOld[v]!=markOld)continue;
       int c=4*delay(u,v)+rent;
       if(m>=0 && m!=n){
         if(a.trees[m]!=originalMap[m] || clearing[v].empty())continue;
         c+=fee+max(0,detours[clearing[v].front()].delta)*(a.owner[u]!=m?2:1);
       }
       q.push(v,u,q.d[u]+c,4*lower(v,t));
     }
   }
   if(u!=t)return false;
   vector<int> path,hits;int length=0;++targetEpoch;
   for(int v=t;v>=0;v=q.par[v]){
     path.push_back(v);onTarget[v]=targetEpoch;if(q.par[v]>=0)length+=delay(v,q.par[v]);
     if(a.owner[v]>=0 && a.owner[v]!=n)hits.push_back(v);
   }
   length+=a.depth[path.back()];if(hits.size()>35 || length>=cap)return false;
   vector<int> selected,usedSection(sections.size()),bestSet;
   int best=cap-length,nodes=0;
   sort(hits.begin(),hits.end(),[&](int i,int j){return clearing[i].size()<clearing[j].size();});
   auto fit=[&](auto &&self,int at,int cost)->void{
     if(++nodes>600 || cost>=best)return;
     while(at<int(hits.size()) && any_of(selected.begin(),selected.end(),[&](int i){
       auto &f=detours[i].freed;return find(f.begin(),f.end(),hits[at])!=f.end();
     }))++at;
     if(at==int(hits.size())){best=cost;bestSet=selected;return;}
     for(int idx:clearing[hits[at]]){
       auto &d=detours[idx];int seg=d.section,m=sections[seg].n;
       if(usedSection[seg] || a.trees[m]!=originalMap[m])continue;
       bool ok=true;
       for(int j=1;j+1<int(d.path.size());j++){
         int v=d.path[j];if(onTarget[v]==targetEpoch || usedNew[v] || (a.owner[v]>=0 && a.owner[v]!=m)){ok=false;break;}
       }
       if(!ok)continue;
       for(int j=1;j+1<int(d.path.size());j++)usedNew[d.path[j]]=1;
       usedSection[seg]=1;selected.push_back(idx);self(self,at+1,cost+d.delta);selected.pop_back();usedSection[seg]=0;
       for(int j=1;j+1<int(d.path.size());j++)usedNew[d.path[j]]=0;
     }
   };
   if(!hits.empty()){fit(fit,0,0);if(bestSet.empty())return false;}
   vector<int> donors;vector<Edges> insert(N);++markOld;
   for(int idx:bestSet){
     auto &d=detours[idx];auto &s=sections[d.section];
     if(insert[s.n].empty())donors.push_back(s.n);
     for(size_t k=1;k<s.path.size();k++)inOld[s.path[k]]=markOld;
     for(size_t k=1;k<d.path.size();k++)insert[s.n].emplace_back(d.path[k],d.path[k-1]);
   }
   for(int m:donors){
     int kept=0;for(auto e:a.trees[m]->edges)if(inOld[e.first]!=markOld){insert[m].push_back(e);++kept;}
     if(3*kept<int(a.trees[m]->edges.size()))return false;
   }
   int before=a.score;save(n);a.remove(n);
   for(int m:donors){save(m);a.remove(m);}
   for(int m:donors)replace(m,move(insert[m]));
   for(int i=int(path.size())-2;i>=0;i--)kept.emplace_back(path[i],path[i+1]);
   replace(n,move(kept));
   if(a.score>=before){rollback();return false;}
   ++proofWins;proofGain+=before-a.score;return true;
 }

} // namespace routing
