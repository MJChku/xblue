// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/refine/move.hpp"
#include "routing/core/geometry.hpp"
#include "routing/parallel/worker.hpp"
#include "routing/schedule/clock.hpp"

namespace routing {

bool Worker::solveBox(int anchor,int side,int effort,int clearing,Edges *overlay,int startX,int startY,bool largeMove){
   ++boxCalls;
   if(startX<0)side=gridLength(side); // explicit coordinates already use scaled dimensions
   int width=min(W,side),height=min(H,side);
   int x0=clamp(px[anchor]-(width/4+rnd(max(1,width/2))),0,W-width);
   int y0=clamp(py[anchor]-(height/4+rnd(max(1,height/2))),0,H-height);
   if(startX>=0){x0=startX;y0=startY;}
   int stride=width+2,plane=stride*(height+2),size=plane*(L+2);
   int dirs[6]={-1,1,-stride,stride,-plane,plane};
   vector<int> vertex(size,-1),piece(size,-1),port(size,-1),fixed(size,-1),glob;
   auto index=[&](int v){return (pz[v]+1)*plane+(py[v]-y0+1)*stride+px[v]-x0+1;};
   auto inside=[&](int v){return v>=0 && px[v]>=x0 && px[v]<x0+width && py[v]>=y0 && py[v]<y0+height;};
   for(int z=0;z<L;++z)for(int y=y0;y<y0+height;y++)for(int x=x0;x<x0+width;x++){
     int v=z*WH+y*W+x,u=index(v);vertex[u]=v;
     if(!overlay && clearing>=0 && (locked[v]==lseq || a.owner[v]==clearing || pin[v]==clearing))fixed[u]=1000000;
     if(a.owner[v]>=0 && a.owner[v]!=clearing && !inside(a.parent[v]))glob.push_back(u);
   }
   vector<BoxPiece> parts;
   for(int root:glob){
     int id=parts.size(),v0=vertex[root],n=a.owner[v0];
     BoxPiece g{n,root,a.parent[v0],{},{}};
     port[root]=id;
     g.old.edges.emplace_back(root,-1);
     for(size_t k=0;k<g.old.edges.size();k++){
       auto [u,p]=g.old.edges[k];int v=vertex[u];piece[u]=id;
       bool isPort=terminal[v]==n;int weight=isPort;
       for(int t:adj[v])if(t>=0 && a.owner[t]==n && a.parent[t]==v){
         if(!inside(t)){weight+=a.load[t];isPort=true;}
         else g.old.edges.emplace_back(index(t),u);
       }
       if(isPort){
         port[u]=id;
         g.exits.emplace_back(u,weight);
         g.old.cost+=weight*(a.depth[v]-a.depth[v0]);
         g.bound+=weight*lower(v0,v);
       }
     }
     // A wholly contained net retains all its original edges.
     if(g.old.edges.size()==a.trees[n]->edges.size() || g.old.edges.size()==1)
       for(auto [u,p]:g.old.edges)port[u]=id;
     parts.push_back(move(g));
   }
   if(largeMove)return annealWindow(parts,vertex,piece,port,x0,y0,width,height,stride,plane);
   int foreign=parts.size();
   vector<int> activePart,exitWeight;
   if(overlay){
     activePart.assign(size,-1);exitWeight.assign(size,-1);
     for(auto [v,p]:*overlay)overlayLoad[v]=terminal[v]==clearing;
     for(auto it=overlay->rbegin();it!=overlay->rend();++it)if(it->second>=0)overlayLoad[it->second]+=overlayLoad[it->first];
     for(auto [v,p]:*overlay){
       overlayDepth[v]=p<0?0:overlayDepth[p]+delay(v,p);
       if(!inside(v)){
         if(inside(p)){int u=index(p);exitWeight[u]=max(0,exitWeight[u])+overlayLoad[v];}
         continue;
       }
       int u=index(v),id;
       if(!inside(p)){
         id=parts.size();parts.push_back({clearing,u,p,{},{}});
         if(port[u]>=0)return false;port[u]=id;
       }else id=activePart[index(p)];
       activePart[u]=id;parts[id].old.edges.emplace_back(u,inside(p)?index(p):-1);
       if(terminal[v]==clearing)exitWeight[u]=max(0,exitWeight[u])+1;
     }
     for(int id=foreign;id<(int)parts.size();id++){
       auto &g=parts[id];int source=vertex[g.root];
       for(auto [u,p]:g.old.edges)if(exitWeight[u]>=0){
         if(port[u]>=0 && port[u]!=id)return false;port[u]=id;
         int v=vertex[u],weight=exitWeight[u];g.exits.emplace_back(u,weight);
         g.old.cost+=weight*(overlayDepth[v]-overlayDepth[source]);g.bound+=weight*lower(v,source);
       }
     }
   }
   int count=parts.size();
   vector<int> starters;
   for(int i=0;i<foreign;i++)if(parts[i].old.cost>parts[i].bound &&
      parts[i].old.edges.size()<a.trees[parts[i].net]->edges.size())starters.push_back(i);
   if(clearing<0 && starters.empty())return false;
   shuffle(starters.begin(),starters.end(),rng);
   stable_sort(starters.begin(),starters.end(),[&](int i,int j){
     return parts[i].old.cost-parts[i].bound>parts[j].old.cost-parts[j].bound;
   });
   vector<int> settled(count),displaced(count),skip(count),dist(size),par(size),built(size),target(size);
   int stamp=0,forced=-1;
   if(overlay){
     for(int i=foreign;i<count;i++)displaced[i]=1;
     forced=activePart[index(anchor)];
     if(forced<0)return false;
   }else if(clearing>=0)for(int i=0;i<count;i++){
     for(auto [u,p]:parts[i].old.edges)if(fixed[u]>=0){
       if(port[u]>=0)return false;
       ++displaced[i];if(forced<0 || displaced[i]>displaced[forced])forced=i;
     }
   }
   if(clearing>=0 && forced<0)return true;
   vector<int> trueDist(size),secondary(size);
   vector<vector<int>> buckets(180);
   auto route=[&](int id,int mask,BoxRoute &out){
     auto &g=parts[id];
     for(int i=0;i<count;i++)skip[i]=i==id || settled[i] || displaced[i] || mask!=0;
     fill(dist.begin(),dist.end(),100000000);
     for(auto &b:buckets)b.clear();
     ++stamp;
     int todo=g.exits.size();
     for(auto [t,w]:g.exits)target[t]=stamp;
     int rotation=rnd(6),anchor=g.exits.size()==1?vertex[g.exits[0].first]:-1;
     auto h=[&](int u){return anchor<0?0:lower(vertex[u],anchor);};
     int start=h(g.root),finish=start;
     if(start>=(int)buckets.size())buckets.resize(start+64);
     dist[g.root]=0;trueDist[g.root]=0;secondary[g.root]=0;buckets[start].push_back(g.root);
     for(int d=start;todo && d<=finish;d++)while(todo && !buckets[d].empty()){
       int u=buckets[d].back();buckets[d].pop_back();
       if(dist[u]+h(u)!=d || built[u]==-stamp)continue;
       built[u]=-stamp;
       if(target[u]==stamp && --todo==0)break;
       for(int j=0;j<6;j++){
         int k=(rotation+j)%6,v=u+dirs[k],global=vertex[v];
         if(global<0 || (pin[global]>=0 && pin[global]!=g.net) ||
            (port[v]>=0 && port[v]!=id) || fixed[v]>=0 || built[v]==-stamp ||
            (piece[v]>=0 && !skip[piece[v]]))continue;
         int other=piece[v];
         bool blocked=other>=0 && other!=id && !displaced[other] && !settled[other];
         int step=(k<4?ld[pz[global]]:via);
         int dd=dist[u]+step+(blocked?mask/10:0);
         int tie=secondary[u]+(blocked?10:0)+(other!=id);
         if(dist[v]<dd || (dist[v]==dd && secondary[v]<=tie))continue;
         int key=dd+h(v);
         if(key>=(int)buckets.size())buckets.resize(key+32);
         dist[v]=dd;secondary[v]=tie;trueDist[v]=trueDist[u]+step;
         par[v]=u;buckets[key].push_back(v);finish=max(finish,key);
       }
     }
     if(todo)return false;
     out.edges.emplace_back(g.root,-1);built[g.root]=stamp;
     for(auto [t,w]:g.exits){
       out.cost+=w*trueDist[t];
       size_t first=out.edges.size();
       for(int v=t;built[v]!=stamp;v=par[v]){
         built[v]=stamp;out.edges.emplace_back(v,par[v]);
       }
       reverse(out.edges.begin()+first,out.edges.end());
     }
     return true;
   };
   vector<BoxRoute> choice(count),best(count);
   vector<int> chosen,bestIds;
   int bestDelta=clearing<0?0:10000000;
   auto search=[&](auto&& self,int id,int delta,int &budget)->void{
     if(budget<=0)return;
     int masks[]={0,10,1,30};
     if(clearing<0 && chosen.empty())swap(masks[0],masks[1]);
     vector<Edges> seen;
     for(int mask:masks){
       if(budget--<=0)return;
       BoxRoute candidate;
       if(!route(id,mask,candidate))continue;
       int change=candidate.cost-parts[id].old.cost;
       if(clearing<0 && chosen.empty() && change>=0)continue;
       if(find(seen.begin(),seen.end(),candidate.edges)!=seen.end())continue;
       seen.push_back(candidate.edges);
       chosen.push_back(id);settled[id]=1;
       for(auto [u,p]:candidate.edges){
         fixed[u]=id;
         if(piece[u]>=0 && piece[u]!=id)++displaced[piece[u]];
       }
       choice[id]=move(candidate);
       int next=-1,lb=delta+change;
       for(int j=0;j<count;j++)if(!settled[j]){
         lb+=min(0,parts[j].bound-parts[j].old.cost);
         if(displaced[j] && (next<0 || displaced[j]>displaced[next]))next=j;
       }
       if(next<0 && delta+change<bestDelta){
         bestDelta=delta+change;bestIds=chosen;
         for(int j:chosen)best[j]=choice[j];
       }else if(next>=0 && lb<bestDelta && chosen.size()<9)self(self,next,delta+change,budget);
       for(auto [u,p]:choice[id].edges){
         fixed[u]=-1;
         if(piece[u]>=0 && piece[u]!=id)--displaced[piece[u]];
       }
       chosen.pop_back();settled[id]=0;
     }
   };
   if(clearing>=0){
     int budget=effort;search(search,forced,0,budget);
   }else for(int k=0;k<min(4,(int)starters.size());k++){
     int budget=effort;search(search,starters[k],0,budget);
   }
   if(bestIds.empty())return false;
   vector<int> owners;vector<Edges> replacements;
   for(int id:bestIds){
     settled[id]=1;int n=parts[id].net;
     if(n!=clearing && find(owners.begin(),owners.end(),n)==owners.end())owners.push_back(n);
   }
   int overlayDelta=0;Edges updated;
   if(overlay){
     for(auto [v,p]:*overlay){
       if(!inside(v)){updated.emplace_back(v,p);continue;}
       int u=index(v),id=activePart[u];
       if(id<0 || !settled[id])return false;
       auto &part=parts[id];
       if(u==part.root){
         overlayDelta+=best[id].cost-part.old.cost;
         for(auto [t,h]:best[id].edges)updated.emplace_back(vertex[t],h<0?p:vertex[h]);
       }
     }

   }
   for(int n:owners){
     Edges e;
     for(auto [v,p]:a.trees[n]->edges){
       if(inside(v)){
         int u=index(v),id=piece[u];
         if(id>=0 && settled[id]){
           if(u==parts[id].root)for(auto [t,h]:best[id].edges)
             e.emplace_back(vertex[t],h<0?p:vertex[h]);
           continue;
         }
       }
       e.emplace_back(v,p);
     }
     replacements.push_back(move(e));
   }
   if(!validPatch(owners,replacements,bestDelta-overlayDelta))return false;
   if(overlay)*overlay=move(updated);
   int before=a.score;
   for(int n:owners){save(n);a.remove(n);}
   for(size_t i=0;i<owners.size();i++)replace(owners[i],move(replacements[i]));
   if(a.score!=before+bestDelta-overlayDelta || (clearing<0 && a.score>=before))abort();
   ++boxWins;boxGain-=bestDelta;boxJoint+=bestIds.size()>1;
   return true;
 }

const Move moves::box{[](Worker& w, const MoveTarget& t) {
    return w.solveBox(w.pickAnchor(t.net,t.vertex,config.SIDE), config.SIDE+w.rnd(3), config.EFFORT);
}};

} // namespace routing
