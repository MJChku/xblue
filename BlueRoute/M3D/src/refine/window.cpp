// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/refine/move.hpp"
#include "routing/core/geometry.hpp"
#include "routing/parallel/worker.hpp"
#include "routing/search/cut.hpp"

namespace routing {

 // Stage a complete local patch and check its predicted delay before touching
 // occupancy. Boundary edits can concatenate edges out of parent-first order.
bool Worker::validPatch(const vector<int>&owners,vector<Edges>&trees,int expected){
   int change=0;int epoch=++proposalEpoch;
   for(size_t k=0;k<owners.size();k++){
     int n=owners[k],root=nets[n].root;
     auto &e=trees[k];bool ordered=true;
     for(auto [v,p]:e){
       if(v<0 || v>=V || p>=V || (p<0 && v!=root) || (pin[v]>=0 && pin[v]!=n))return false;
       if(proposalStamp[v]==epoch)return false;
       int m=a.owner[v];
       if(m>=0 && m!=n && find(owners.begin(),owners.end(),m)==owners.end())return false;
       if(p>=0 && find(adj[v].begin(),adj[v].end(),p)==adj[v].end())return false;
       if(p>=0 && proposalStamp[p]!=epoch)ordered=false;
       proposalStamp[v]=epoch;proposalParent[v]=p;
     }
     if(!ordered){
       Edges sorted;vector<int> queue{root};
       for(size_t j=0;j<queue.size();j++){
         int v=queue[j];sorted.emplace_back(v,proposalParent[v]);
         for(int t:adj[v])if(t>=0 && proposalStamp[t]==epoch && proposalParent[t]==v)queue.push_back(t);
         if(queue.size()>e.size())return false;
       }
       if(sorted.size()!=e.size())return false;
       e=move(sorted);
     }
     if(e.empty() || e.front()!=make_pair(root,-1))return false;
     for(int t:nets[n].sink)if(a.owner[t]==n && proposalStamp[t]!=epoch)return false;
     int score=0;
     for(auto [v,p]:e){proposalDepth[v]=p<0?0:proposalDepth[p]+delay(v,p);if(terminal[v]==n)score+=proposalDepth[v];}
     change+=score-a.trees[n]->score;
   }
   return change==expected;
 }

 // Clear part of the cheapest candidate branch before seating it. The shadow
 // lasts one proposal only. Other trees keep their pins and downstream
 // subtrees and can choose another attachment around the reserved passage.
bool Worker::corridorGroup(int x,int y,int side,double temperature){
   ++groupsTried;
   int anchor=-1,n=-1,rank=-1,lowest=*min_element(ld.begin(),ld.end());
   for(int i=0;i<250;i++){
     int v=rnd(L)*WH+(y+rnd(side))*W+x+rnd(side),m=a.owner[v];
     if(m<0 || a.parent[v]<0 || !a.load[v])continue;
     int p=a.parent[v];
     int slow=pz[p]==pz[v]?ld[pz[v]]-lowest:2;
     if(!slow)continue;
     int value=(3+slow*6+min(35,a.depth[v]-lower(nets[m].root,v)))*a.load[v]*(1+rnd(12));
     if(value>rank){n=m;anchor=v;rank=value;}
   }
   if(forcedAnchor>=0 && a.owner[forcedAnchor]>=0 && a.parent[forcedAnchor]>=0){
     anchor=forcedAnchor;n=a.owner[anchor];
   }
   if(anchor<0)return false;
   int target=anchor;
   while(a.interior(target))target=a.kid[target];
   if(target==nets[n].root)return false;
   wrong=bias=0;share=8;shove=3+rnd(15);recursive=1;
   threshold=1024;joint=1;secondOrder=rnd(2);radius=6+rnd(8);rotation=rnd(6);noise=rng();
   clearanceRate=cutClearRate=0;groupDeadline=0;kickCenter=-1;jitter=rnd(4);thermalLayer=3+rnd(6);
   ++rseq;++sseq;++bseq;sub[target]=sseq;
   for(auto [v,p]:a.trees[n]->edges)if(p>=0 && sub[p]==sseq)sub[v]=sseq;
   for(int v=a.parent[target];v>=0 && a.interior(v);v=a.parent[v])removed[v]=rseq;
   vector<int> desired;
   bool found=attachPath(n,target,max(1,a.load[target]),true,desired);
   if(!found){thermalLayer=0;return false;}
   ++shadowEpoch;
   vector<int> blockers,ends(N,-1),weight(N);
   for(int v:desired){
     shadow[v]=shadowEpoch;
     int m=a.owner[v];if(m<0 || m==n || pin[v]>=0)continue;
     if(ends[m]<0)blockers.push_back(m);
     ++weight[m];
     if(ends[m]<0 || a.depth[v]>a.depth[ends[m]])ends[m]=v;
   }
   if(blockers.empty() && forcedAnchor<0){thermalLayer=0;return false;}
   shuffle(blockers.begin(),blockers.end(),rng);
   if(rnd(2))stable_sort(blockers.begin(),blockers.end(),[&](int i,int j){return weight[i]>weight[j];});
   auto prior=a.trees;
   shadowFee=24+rnd(85);
   for(int i=0;i<min(8,(int)blockers.size());i++){
     int m=blockers[i],v=ends[m];if(a.owner[v]!=m)continue;
     int hops=3+rnd(13);while(hops-- && a.interior(v))v=a.kid[v];
     threshold=6+int(temperature)*2;shove=18+rnd(45);rotation=rnd(6);
     if(v!=nets[m].root && branch(m,v,true,3,true))forget();
   }
   shadowFee=0;thermalLayer=3+rnd(6);threshold=12+int(temperature)*3;shove=5+rnd(20);
   if(a.owner[target]==n && branch(n,target,true,6,true)){forget();++leadFit;}
   thermalLayer=0;windowOwners.clear();
   for(int i=0;i<N;i++)if(prior[i]!=a.trees[i] && prior[i]->edges!=a.trees[i]->edges)windowOwners.push_back(i);
   if(windowOwners.empty()){return false;}
   ++groupsFit;return true;
 }

bool Worker::annealWindow(vector<BoxPiece>& pieces,const vector<int>& vertex,const vector<int>& originalPiece,
                   const vector<int>& port,int x0,int y0,int width,int height,int stride,int plane){
   int count=pieces.size(),size=vertex.size();
   if(count<2 || (width==W && height==H))return false;
   if(size>(int)q.d.size()){
     q.d.resize(size);q.par.resize(size);q.closed.resize(size);q.stamp.resize(size);
   }
   vector<int> used(size,-1),built(size,-1),depth(size),rank(count),order(count);
   vector<BoxRoute> candidate(count);
   vector<int> weight(count),complete(count),mark(count,-1);
   int fee=rnd(4),crossFee=rnd(7),viaFee=rnd(4),dirs[]={-1,1,-stride,stride,-plane,plane};
   iota(order.begin(),order.end(),0);
   for(int id:order){
     auto &g=pieces[id];int slow=0;
     for(auto [u,p]:g.old.edges)if(p>=0){
       int v=vertex[u],h=vertex[p];
       slow+=a.load[v]*(pz[v]!=pz[h]?2:ld[pz[v]]-*min_element(ld.begin(),ld.end()));
     }
     rank[id]=(slow+g.old.cost-g.bound+1)*(1+rnd(16));
   }
   shuffle(order.begin(),order.end(),rng);
   if(rnd(5))stable_sort(order.begin(),order.end(),[&](int i,int j){return rank[i]>rank[j];});
   int available=0,lowest=*min_element(ld.begin(),ld.end());
   for(int id:order){
     auto &g=pieces[id];auto &r=candidate[id];
     if(g.old.edges.size()==1)continue;
     // A one-axis path meeting its physical lower bound may be needed by
     // another route. Occasionally replan it even if it cannot itself gain.
     auto exits=g.exits;shuffle(exits.begin(),exits.end(),rng);
     int rotate=rnd(6),orientation=rnd(2)?1:-1;
     built[g.root]=id;depth[g.root]=0;r.edges={{g.root,-1}};
     bool ok=true;
     for(auto [target,load]:exits){
       if(built[target]!=id){
         q.reset();int dest=vertex[target];
         for(auto [v,p]:r.edges)q.push(v,-1,depth[v]*2,2*lower(vertex[v],dest));
         int v;
         while((v=q.pop())>=0 && v!=target){
           for(int j=0;j<6;j++){
             int k=(rotate+j*orientation+6)%6,u=v+dirs[k],site=vertex[u];
             if(site<0 || built[u]==id || q.closed[u]==q.epoch || used[u]>=0 ||
                (port[u]>=0 && port[u]!=id) || (pin[site]>=0 && pin[site]!=g.net))continue;
             int step=k<4?ld[pz[site]]:via;
             int penalty=(tutorFee && teacher[site]!=g.net?tutorFee:0)+(k<4?fee*(step-lowest):viaFee)+(originalPiece[u]>=0 && originalPiece[u]!=id?crossFee:0);
             q.push(u,v,q.d[v]+2*step+penalty,2*lower(site,dest));
           }
         }
         if(v<0){ok=false;break;}
         size_t first=r.edges.size();
         for(int u=target;built[u]!=id;u=q.par[u])r.edges.emplace_back(u,q.par[u]);
         reverse(r.edges.begin()+first,r.edges.end());
         for(size_t j=first;j<r.edges.size();j++){
           auto [u,p]=r.edges[j];built[u]=id;depth[u]=depth[p]+delay(vertex[u],vertex[p]);
         }
       }
       r.cost+=load*depth[target];
     }
     if(!ok)continue;
     bool changed=g.old.edges.size()!=r.edges.size();
     for(auto [u,p]:r.edges){
       used[u]=id;
       if(originalPiece[u]!=id || (p>=0 && a.parent[vertex[u]]!=vertex[p]))changed=true;
     }
     if(!changed)continue;
     complete[id]=1;
     weight[id]=(g.old.cost-r.cost)*8+1+rnd(8*credit+1);
     available+=max(0,weight[id]);
   }
   if(!available)return false;
   CutGraph graph(count+2);
   for(int i=0;i<count;i++){
     if(!complete[i]){graph.edge(i+2,1,available+1);continue;}
     if(weight[i]>0)graph.edge(0,i+2,weight[i]);
     if(weight[i]<0)graph.edge(i+2,1,-weight[i]);
     for(auto [u,p]:candidate[i].edges){
       int j=originalPiece[u];
       if(j>=0 && i!=j && mark[j]!=i){graph.edge(i+2,j+2,available+1);mark[j]=i;}
     }
   }
   graph.solve();
   vector<int> selected(count),changedNet(N);windowOwners.clear();int delta=0;
   for(int i:order)if(graph.level[i+2]>=0 && complete[i]){
     selected[i]=1;delta+=candidate[i].cost-pieces[i].old.cost;
     int n=pieces[i].net;if(!changedNet[n]++)windowOwners.push_back(n);
   }
   if(windowOwners.empty())return false;
   vector<Edges> updates;
   for(int n:windowOwners){
     Edges e;
     for(auto [v,p]:a.trees[n]->edges){
       int x=px[v]-x0,y=py[v]-y0;
       if(x>=0 && y>=0 && x<width && y<height){
         int u=(pz[v]+1)*plane+(y+1)*stride+x+1,id=originalPiece[u];
         if(id<0)return false;
         if(selected[id]){
           if(u==pieces[id].root)for(auto [t,h]:candidate[id].edges)e.emplace_back(vertex[t],h<0?p:vertex[h]);
           continue;
         }
       }
       e.emplace_back(v,p);
     }
     updates.push_back(move(e));
   }
   if(!validPatch(windowOwners,updates,delta))return false;
   for(int n:windowOwners){save(n);a.remove(n);}
   for(size_t i=0;i<windowOwners.size();i++)replace(windowOwners[i],move(updates[i]));
   forget();return true;
 }

const Move moves::repack{[](Worker& w, const MoveTarget& t) {
    return w.repack(t.vertex);
}};

} // namespace routing
