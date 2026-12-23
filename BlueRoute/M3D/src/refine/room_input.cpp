// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/core/json.hpp"
#include "routing/refine/make_room.hpp"
#include <stdexcept>

namespace routing::room {
Layout readBoard(const string& path){
  ifstream file(path);
  if(!file)throw invalid_argument("Cannot open make-room post-pass input");
  stringstream contents; contents<<file.rdbuf();
  const string data=contents.str();
  const J doc=P{data.c_str()}.v();
  Layout board;
  auto vertex=[](const J& p){
    int x=p.a.at(0).n,y=p.a.at(1).n,z=p.a.at(2).n;
    if(x<0 || x>=W || y<0 || y>=H || z<0 || z>=L)throw invalid_argument("Invalid input vertex");
    return x+W*y+WH*z;
  };
  vector<int> depth(V),seen(V,-1);
  for(auto &r:doc["routes"].a){
    int n=r["net"].n;
    if(n<0 || n>=N || board.trees[n])throw invalid_argument("Invalid net index");
    unordered_map<int,vector<int>> links;
    for(auto &e:r["edges"].a){
      int u=vertex(e.a.at(0)),v=vertex(e.a.at(1));
      links[u].push_back(v);links[v].push_back(u);
    }
    auto tree=make_shared<Tree>();
    const int root=nets[n].root;
    tree->edges.emplace_back(root,-1);seen[root]=n;
    for(size_t i=0;i<tree->edges.size();i++){
      auto [u,p]=tree->edges[i];
      for(int v:links[u])if(v!=p){
        if(seen[v]==n)throw invalid_argument("Cycle in input");
        seen[v]=n;tree->edges.emplace_back(v,u);tree->space+=spaceCost(u,v);
      }
    }
    if(tree->edges.size()!=1+r["edges"].a.size())throw invalid_argument("Disconnected input");
    tree->score=treeDelay(routingCase,n,tree->edges,depth);
    board.put(n,tree);
  }
  return board;
}
}
