// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include <optional>
#include "routing/core/geometry.hpp"
#include "routing/core/layout.hpp"
#include "routing/core/verify.hpp"
#include "routing/parallel/incumbent.hpp"

namespace routing {

// The owner map below belongs to the independent verifier. A baseline layout
// consists of immutable trees held by shared_ptr, independent of router caches.
namespace {
 struct Last {
   vector<Ptr> trees=vector<Ptr>(N);
   vector<int> owner=vector<int>(V,-1),depth=vector<int>(V),changed;
   int score=0;
   void invalidate(){fill(owner.begin(),owner.end(),-1);fill(trees.begin(),trees.end(),nullptr);score=0;}
 };
thread_local std::optional<Last> verification;
}
void resetVerification() { verification.reset(); }

bool verifyChanged(const Layout &layout,array<int,3> &classes){
 if (!verification) verification.emplace();
 auto& last = *verification;
 if(int(layout.trees.size())!=N)return false;
 last.changed.clear();
 for(int n=0;n<N;n++){
   if(!layout.trees[n])return false;
   if(layout.trees[n]!=last.trees[n])last.changed.push_back(n);
 }
 for(int n:last.changed)if(auto &old=last.trees[n]){
   for(auto [v,p]:old->edges)last.owner[v]=-1;
   last.score-=old->score;
 }
 auto bad=[&](){last.invalidate();return false;};
 for(int n:last.changed){
   auto &tree=layout.trees[n];int root=nets[n].root;
   if(tree->edges.empty() || tree->edges.front()!=make_pair(root,-1))return bad();
   for(auto [v,p]:tree->edges){
     if(v<0 || v>=V || last.owner[v]>=0 || (pin[v]>=0 && pin[v]!=n))return bad();
     if(v==root)last.depth[v]=0;
     else{
       if(p<0 || p>=V || last.owner[p]!=n || find(adj[v].begin(),adj[v].end(),p)==adj[v].end())return bad();
       last.depth[v]=last.depth[p]+delay(p,v);
     }
     last.owner[v]=n;
   }
   int cost=0;
   for(int t:nets[n].sink){if(last.owner[t]!=n)return bad();cost+=last.depth[t];}
   if(cost!=tree->score)return bad();
   last.score+=cost;last.trees[n]=tree;
 }
 if(last.score!=layout.score)return bad();
 classes={last.score,0,0};recordVerified(layout);return true;
}

bool verified(const Layout &layout, array<int,3> &classes){
  if(true && verifyChanged(layout,classes))return true;
  if(int(layout.trees.size())!=N){fprintf(stderr,"verify line %d\n",__LINE__);return false;}
  vector<int> owner(V,-1),distance(V);
  classes={};
  for(int n=0;n<N;n++){
    auto &tree=layout.trees[n];int root=nets[n].root;
    if(!tree || tree->edges.empty() || tree->edges.front()!=make_pair(root,-1)){fprintf(stderr,"verify line %d\n",__LINE__);return false;}
    for(auto [v,p]:tree->edges){
      if(v<0 || v>=V || owner[v]>=0 || (pin[v]>=0 && pin[v]!=n)){fprintf(stderr,"verify line %d\n",__LINE__);return false;}
      if(v==root)distance[v]=0;
      else{
        if(p<0 || p>=V || owner[p]!=n ||
           find(adj[v].begin(),adj[v].end(),p)==adj[v].end()){fprintf(stderr,"verify line %d\n",__LINE__);return false;}
        distance[v]=distance[p]+delay(p,v);
      }
      owner[v]=n;
    }
    int cost=0;
    for(int t:nets[n].sink){if(owner[t]!=n){fprintf(stderr,"verify line %d\n",__LINE__);return false;}cost+=distance[t];}
    if(cost!=tree->score){fprintf(stderr,"verify line %d\n",__LINE__);return false;}
    classes[0]+=cost;
  }
  if(accumulate(classes.begin(),classes.end(),0)!=layout.score)return false;
  recordVerified(layout);return true;
}

bool checkedRoute(const Layout &layout){
  array<int,3> classes;
  return verified(layout,classes);
}

} // namespace routing
