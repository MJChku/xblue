// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/core/geometry.hpp"
#include "routing/core/types.hpp"

namespace routing {

struct Layout {
 vector<Ptr> trees;
 vector<int> owner,child,kid,parent,depth,load;
 int score=0,space=0;
 uint64_t revision=0;
 Layout():trees(N),owner(V,-1),child(V),kid(V),parent(V),depth(V),load(V){}
 void remove(int n){
   if(!trees[n]) return;
   if(config.WALKFAST==12 || (config.WALKFAST==13 || config.WALKFAST==14))++revision;
   for(auto [v,p]:trees[n]->edges)if(owner[v]==n)owner[v]=-1;
   space-=trees[n]->space;score-=trees[n]->score; trees[n].reset();
 }
 void put(int n,Ptr tree){
   if(config.WALKFAST==12 || (config.WALKFAST==13 || config.WALKFAST==14))++revision;
   trees[n]=tree; score+=tree->score;space+=tree->space;
   for(auto [v,p]:tree->edges){
     owner[v]=n; parent[v]=p; child[v]=0; load[v]=terminal[v]==n;
     if(p>=0){++child[p];kid[p]=v;depth[v]=depth[p]+delay(v,p);}
     else depth[v]=0;
   }
   for(auto i=tree->edges.rbegin();i!=tree->edges.rend();++i)
     if(i->second>=0) load[i->second]+=load[i->first];
 }
 bool interior(int v) const {return pin[v]<0 && child[v]==1 && parent[v]>=0;}
};

int treeTotal(const vector<Ptr> &trees);

} // namespace routing
