// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include <optional>
#include "routing/config/config.hpp"
#include "routing/core/geometry.hpp"
#include "routing/core/layout.hpp"
#include "routing/core/verify.hpp"
#include "routing/parallel/incumbent.hpp"
#include "routing/parallel/team.hpp"
#include "routing/parallel/worker.hpp"
#include "routing/refine/weave.hpp"
#include "routing/schedule/clock.hpp"
#include "routing/search/cut.hpp"

namespace routing {

namespace { thread_local std::optional<AnchorScratch> weaveScratch; }
void resetWeave() { weaveScratch.reset(); }

int weave(const vector<Ptr>&baseTrees,const vector<Ptr>&source,vector<Ptr>&result,const Patch *patch){
   workClock.units+=200;if(!weaveScratch)weaveScratch.emplace();
   auto &s=*weaveScratch;++s.serial;
   struct NetParts {int n;vector<int> id[2];};
   vector<NetParts> diffs;
   vector<int> gain,allowed,owner;
   for(int n=0;n<N;n++)if(baseTrees[n]!=source[n]){
     auto &ids=diffs.emplace_back();ids.n=n;
     ++s.epoch;int root=nets[n].root;
     const Tree *tree[2]={baseTrees[n].get(),source[n].get()};
     bool canSplit=nets[n].sink.size()<63;
     for(int k=0;k<2;k++){
       auto &side=s.side[k];auto &e=tree[k]->edges;
       for(auto [v,p]:e){
         side.seen[v]=s.epoch;side.children[v]=0;side.parent[v]=p;side.mask[v]=0;side.load[v]=terminal[v]==n;
         if(p>=0){
           int bit=v-p==1?0:v-p==-1?1:v-p==W?2:v-p==-W?3:v-p==WH?4:5;
           side.children[p]|=1<<bit;
         }
       }
       if(canSplit)for(size_t i=0;i<nets[n].sink.size();i++)side.mask[nets[n].sink[i]]=1ULL<<i;
       for(auto it=e.rbegin();it!=e.rend();++it)if(it->second>=0){
         side.mask[it->second]|=side.mask[it->first];
         side.load[it->second]+=side.load[it->first];
       }
     }
     auto &base=s.side[0],&alt=s.side[1];
     for(int t:nets[n].sink)if(base.mask[t]!=alt.mask[t])canSplit=false;
     int first=gain.size();
     auto add=[&](int v){s.tag[v]=s.epoch;s.anchor[v]=gain.size();gain.push_back(0);};
     add(root);
     if(canSplit)for(auto [v,p]:tree[0]->edges)if(p>=0 && alt.seen[v]==s.epoch && base.mask[v] && base.mask[v]==alt.mask[v] &&
        (terminal[v]==n || p!=alt.parent[v] || base.children[v]!=alt.children[v]))add(v);
     auto partition=[&](bool split){
       for(int k=0;k<2;k++){
         auto &side=s.side[k];auto &id=ids.id[k];id.clear();id.reserve(tree[k]->edges.size());
         for(auto [v,p]:tree[k]->edges){
           int parent=p<0?first:side.nearest[p];
           bool boundary=v==root || (split && s.tag[v]==s.epoch);
           if(boundary){
             if(k==0)s.incoming[v]=parent;
             else if(parent!=s.incoming[v])return false;
           }
           side.nearest[v]=boundary?s.anchor[v]:parent;id.push_back(parent);
         }
       }
       return true;
     };
     if(!partition(canSplit)){gain.resize(first+1);partition(false);}
     if(patch){allowed.resize(gain.size(),0);owner.resize(gain.size(),n);}
     for(int k=0;k<2;k++){
       auto &side=s.side[k];auto &e=tree[k]->edges;
       for(size_t i=0;i<e.size();i++){
         auto [v,p]=e[i];int id=ids.id[k][i];
         if(patch && k && abs(px[v]-patch->x)<=patch->r && abs(py[v]-patch->y)<=patch->r &&
            (base.seen[v]!=s.epoch || base.parent[v]!=p))allowed[id]=1;
         if(!k){s.basePiece[v]=id;s.baseStamp[v]=s.serial;}
         if(p>=0)gain[id]+=(k?-1:1)*side.load[v]*delay(v,p);
       }
     }
   }
   int gross=0;for(int g:gain)gross+=max(0,g);
   if(!gross)return 0;
   CutGraph graph(gain.size()+2);
   for(size_t i=0;i<gain.size();i++){
     if(patch && !allowed[i])graph.edge(i+2,1,gross+1);
     if(gain[i]>0)graph.edge(0,i+2,gain[i]);
     if(gain[i]<0)graph.edge(i+2,1,-gain[i]);
   }
   for(auto &d:diffs){
     auto &e=source[d.n]->edges;
     int prev=-1,prev2=-1;
     for(size_t i=0;i<e.size();i++){
       int v=e[i].first,from=d.id[1][i];if(s.baseStamp[v]!=s.serial)continue;
       int to=s.basePiece[v];
       if(from!=to && (from!=prev || to!=prev2)){
         int boundary=patch && owner[from]!=owner[to]?patch->fee:gross+1;
         graph.edge(from+2,to+2,boundary);
       }
       prev=from;prev2=to;
     }
   }
   graph.solve();int actual=0;
   for(size_t i=0;i<gain.size();i++)if(graph.level[i+2]>=0)actual+=gain[i];
   if(actual<=0)return 0;
   vector<pair<int,Ptr>> updates;int checked=0;
   for(auto &d:diffs){
     int n=d.n,root=nets[n].root;auto &old=baseTrees[n];auto &donor=source[n];
     int kept=count_if(d.id[0].begin(),d.id[0].end(),[&](int i){return graph.level[i+2]<0;});
     if(kept==(int)d.id[0].size() && none_of(d.id[1].begin(),d.id[1].end(),[&](int i){return graph.level[i+2]>=0;}))continue;
     if(!kept && all_of(d.id[1].begin(),d.id[1].end(),[&](int i){return graph.level[i+2]>=0;})){updates.emplace_back(n,donor);checked+=old->score-donor->score;continue;}
     ++s.epoch;auto &a=s.side[0];int expected=0;
     for(int k=0;k<2;k++){
       auto &e=(k?donor:old)->edges;
       for(size_t i=0;i<e.size();i++)if((graph.level[d.id[k][i]+2]>=0)==bool(k)){
         auto [v,p]=e[i];if(a.seen[v]==s.epoch)return 0;
         a.seen[v]=s.epoch;a.parent[v]=p;++expected;
       }
     }
     if(a.seen[root]!=s.epoch || a.parent[root]>=0)return 0;
     auto t=make_shared<Tree>();t->edges.emplace_back(root,-1);a.nearest[root]=0;
     for(size_t i=0;i<t->edges.size();i++){
       int v=t->edges[i].first;
       if(terminal[v]==n)t->score+=a.nearest[v];
       for(int u:adj[v])if(u>=0 && a.seen[u]==s.epoch && a.parent[u]==v){
         a.nearest[u]=a.nearest[v]+delay(v,u);t->space+=spaceCost(v,u);t->edges.emplace_back(u,v);
       }
     }
     if((int)t->edges.size()!=expected)return 0;
     for(int sink:nets[n].sink)if(a.seen[sink]!=s.epoch)return 0;
     checked+=old->score-t->score;updates.emplace_back(n,move(t));
   }
   if(checked!=actual)return 0;
   result=baseTrees;
   for(auto &update:updates)result[update.first]=update.second;
   return actual;
 }

int anchorMix(const vector<Ptr>&source){
   vector<Ptr> result;
   int gain=weave(team->best->trees,source,result);
   if(gain<=0)return 0;
   vector<int> diff;
   for(int n=0;n<N;n++)if(team->best->trees[n]!=result[n])diff.push_back(n);
   for(int n:diff)team->best->remove(n);
   for(int n:diff)team->best->put(n,result[n]);
   ++team->accepted;return gain;
 }

int mixLocked(const vector<Ptr> &source){

  vector<int> diff;int gross=0;
  for(int n=0;n<N;n++)if(team->best->trees[n]!=source[n]){
    diff.push_back(n);gross+=max(0,team->best->trees[n]->score-source[n]->score);
  }
  if(!gross)return 0;
  CutGraph graph(N+2);vector<int> marked(N,-1);
  for(int n:diff){
    int gain=team->best->trees[n]->score-source[n]->score;
    if(gain>0)graph.edge(0,n+2,gain);
    if(gain<0)graph.edge(n+2,1,-gain);
    for(auto [v,p]:source[n]->edges){
      int other=team->best->owner[v];
      if(other>=0 && other!=n && marked[other]!=n){
        marked[other]=n;graph.edge(n+2,other+2,gross+1);
      }
    }
  }
  graph.solve();int before=team->best->score;
  for(int n:diff)if(graph.level[n+2]>=0)team->best->remove(n);
  for(int n:diff)if(graph.level[n+2]>=0)team->best->put(n,source[n]);
  if(team->best->score<before)++team->accepted;
  return before-team->best->score;
}

int recombine(Worker &w,bool pull){
  if(w.a.score<incumbent.score)checkedRoute(w.a);
  if(config.ASYNCWEAVE){
    vector<Ptr> snapshot,child;
    {lock_guard guard(team->lock);snapshot=team->best->trees;}
    int before=0;for(auto &t:snapshot)before+=t->score;
    int gain=weave(snapshot,w.a.trees,child);
    if(w.a.score<before-gain){gain=before-w.a.score;child=w.a.trees;}
    if(!child.empty() && gain){
      Layout candidate;loadSnapshot(candidate,child);
      if(checkedRoute(candidate)){
        lock_guard guard(team->lock);
        if(candidate.score<team->best->score){
          gain=team->best->score-candidate.score;
          *team->best=move(candidate);++team->accepted;
          if(team->best->score<team->verified.score){
            team->verified.trees=child;team->verified.score=team->best->score;
          }
        }else gain=0;
      }else gain=0;
    }
    if(pull){
      vector<Ptr> blended;
      if(weave(w.a.trees,snapshot,blended)>0){loadSnapshot(w.a,blended);}
    }
    return gain;
  }
  vector<Ptr> snapshot,result;
  auto& rounds=w.recombinations;
  if(++rounds%max(1,config.SPLICERATE)==0){
    {lock_guard guard(team->lock);snapshot=team->best->trees;}
    weave(snapshot,w.a.trees,result);
  }
  lock_guard guard(team->lock);
  int gain=mixLocked(result.empty()?w.a.trees:result);
  team->verified.save(*team->best);
  if(pull){
    // Take improvements from the shared incumbent while retaining the
    // worker's alternative choices in the region currently being explored.
    vector<int> root(N),value(N),diff;iota(root.begin(),root.end(),0);
    auto id=[&](int i){while(root[i]!=i){root[i]=root[root[i]];i=root[i];}return i;};
    for(int n=0;n<N;n++)if(team->best->trees[n]!=w.a.trees[n]){
      diff.push_back(n);
      for(auto [v,p]:w.a.trees[n]->edges){
        int m=team->best->owner[v];if(m>=0 && m!=n)root[id(m)]=id(n);
      }
    }
    for(int n:diff)value[id(n)]+=w.a.trees[n]->score-team->best->trees[n]->score;
    for(int n:diff)if(value[id(n)]>0)w.a.remove(n);
    for(int n:diff)if(value[id(n)]>0)w.a.put(n,team->best->trees[n]);
  }
  return gain;
}

} // namespace routing
