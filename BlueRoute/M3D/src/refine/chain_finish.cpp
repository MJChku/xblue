// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
// Fixed-work record-reproduction finish.
// This implements its standard eight-order configuration using the project's
// existing worker queue. The R33 move is in make_room.cpp.
#include "routing/parallel/team.hpp"
#include "routing/search/chain_wave.hpp"
#include "routing/schedule/phases.hpp"
#include "routing/refine/chain_finish.hpp"

namespace routing {
namespace {
struct ChainEdit {vector<int> ids;vector<Ptr> trees;};
struct ChainWorker : Worker {
 ChainWave search;
 ChainWorker(uint32_t seed,const ChainGeometry& geometry):Worker(seed),search(geometry){}
 vector<unsigned char> chainOwner;
 int chainBound(int n) const {
   int cost=0;
   for(int t:nets[n].sink)cost+=lower(nets[n].root,t);
   return cost;
 }
 bool chainFits(Ptr tree,int stamp) const {
   for(auto [v,p]:tree->edges)if(groupBan[v]==stamp)return false;
   return true;
 }
 Ptr chainShortest(int n,int cap,int stamp){
   auto targets=nets[n].sink;
   shuffle(targets.begin(),targets.end(),rng);
   int root=nets[n].root,remaining=chainBound(n),rot=rnd(6);
   auto tree=make_shared<Tree>();tree->edges.emplace_back(root,-1);
   ++treeStamp;groupTree[root]=treeStamp;groupDepth[root]=0;
   for(int t:targets){
     remaining-=lower(root,t);
     int ceiling=cap-remaining-tree->score;
     if(ceiling<lower(root,t))return {};
     if(groupTree[t]!=treeStamp){
       bool packed=search.grid.bounds && ceiling<200000;
       if(packed){
         search.pins(n,true);
         bool found=search.path<false>(tree->edges,groupDepth,root,t,ceiling,rot,stamp,0);
         search.pins(n,false);
         if(!found)return {};
       }else{
       q.reset();
       for(auto [v,p]:tree->edges){
         int h=lower(v,t);
         if(groupDepth[v]+h<=ceiling)q.push(v,-1,groupDepth[v],h);
       }
       int u;
       while((u=q.pop())>=0 && u!=t){
         for(auto step=rotatedSteps[u].begin()+rot,end=step+6;step!=end;++step){
           int v=step->to;
           if(v<0 || q.closed[v]==q.epoch || groupBan[v]==stamp ||
              (pin[v]>=0 && pin[v]!=n) || (a.owner[v]>=0 && groupIndex[a.owner[v]]<0))continue;
           int g=q.d[u]+step->cost,h=lower(v,t);
           if(g+h<=ceiling)q.push(v,u,g,h);
         }
       }
       if(u!=t)return {};
       }
       auto start=tree->edges.size();
       for(int v=t;groupTree[v]!=treeStamp;){
         int p=packed?search.previous(v):q.par[v];tree->edges.emplace_back(v,p);v=p;
       }
       reverse(tree->edges.begin()+start,tree->edges.end());
       for(size_t i=start;i<tree->edges.size();i++){
         auto [v,p]=tree->edges[i];
         groupTree[v]=treeStamp;groupDepth[v]=groupDepth[p]+delay(v,p);tree->space+=spaceCost(v,p);
       }
     }
     tree->score+=groupDepth[t];if(tree->score+remaining>cap)return {};
   }
   auto old=a.trees[n];
   if(old->score==tree->score && chainFits(old,stamp) && rnd(10))return old;
   return tree;
 }
 // Find a strictly shorter physical root-to-pin path. A one-shot price for
 // entering an occupied run steers probes toward fewer independent owners.
 vector<int> chainOwners(int n,bool seed,int reserved,int surplus){
   int root=nets[n].root,t=-1,best=-1;
   for(int sink:nets[n].sink){
     int deficit=a.depth[sink]-lower(root,sink);
     int contacts=0;
     if(!seed)for(int u=sink;u>=0;u=a.parent[u])contacts+=groupBan[u]==reserved;
     int rank=(1+deficit)*(2+rnd(12))+100000*contacts;
     if(rank>best){best=rank;t=sink;}
   }
   const int old=a.depth[t],toll=rnd(3)?3+rnd(9):0,rot=rnd(6);
   // A donor can spend part of the sampled target deficit to clear its requested cells.
   const int cap=seed?old-1:old+surplus;
   bool packed=search.grid.bounds && cap<200000;
   vector<int> hits;
   if(packed){
     search.pins(n,true);
     bool found=search.path<true>({},groupDepth,root,t,cap,rot,reserved,toll);
     search.pins(n,false);
     if(!found)return hits;
   }else{
   q.reset();
   q.push(root,-1,0,lower(root,t));
   int u;
   while((u=q.pop())>=0 && u!=t){
     for(auto step=rotatedSteps[u].begin()+rot,end=step+6;step!=end;++step){
       int v=step->to;
       if(v<0 || groupBan[v]==reserved || q.closed[v]==q.epoch || (pin[v]>=0 && pin[v]!=n))continue;
       int m=a.owner[v];
       int fee=(m>=0 && groupIndex[m]<0)?(a.owner[u]==m?toll/5:toll):0;
       int g=q.d[u]+step->cost+fee,h=lower(v,t);
       if(g+h<=cap)q.push(v,u,g,h);
     }
   }
   if(u!=t)return hits;
   }
   for(int v=t;v>=0;v=packed?search.previous(v):q.par[v]){
     groupBan[v]=reserved;search.reserve(v,reserved);
     int m=a.owner[v];
     if(m>=0 && groupIndex[m]<0 && find(hits.begin(),hits.end(),m)==hits.end())hits.push_back(m);
   }
   shuffle(hits.begin(),hits.end(),rng);
   return hits;
 }
 void propose(vector<ChainEdit>& edits){
   if(chainOwner.empty())chainOwner.resize(V);
   int first=-1,rank=-1;
   for(int i=0;i<8;i++){
     int n=rnd(N),key=a.trees[n]->score-chainBound(n);
     if(key>rank){first=n;rank=key;}
   }
   if(rank<=0 || N<=4)return;
   constexpr int sizes[]={4,6,8,12,16,20};
   int cap=min(N-1,sizes[rnd(6)]);
   vector<int> ids{first};
   groupIndex[first]=0;search.release(a,first,true);
   struct Reset{
     vector<int>& index;const vector<int>& ids;
     ChainWorker& w;
     ~Reset(){for(int n:ids){index[n]=-1;w.search.release(w.a,n,false);}}
   } reset{groupIndex,ids,*this};
   int reserved=++banStamp;
   const int surplus=min(48,rank/2);
   // Expand in breadth-first order; the target controls the first level.
   for(size_t j=0;j<ids.size() && int(ids.size())<cap;j++){
     auto hits=chainOwners(ids[j],j==0,reserved,surplus);
     for(int m:hits){
       groupIndex[m]=ids.size();ids.push_back(m);search.release(a,m,true);
       if(int(ids.size())==cap)break;
     }
   }
   int k=ids.size();
   if(k<4)return;
   vector<Ptr> free(k),chosen(k),winner;
   int old=0,bound=0;
   int stamp=++banStamp;
   for(int i=0;i<k;i++){
     int n=ids[i];old+=a.trees[n]->score;
     // Its incumbent proves feasibility under this ceiling.
     free[i]=chainShortest(n,a.trees[n]->score,stamp);
     if(!free[i])throw logic_error("missing feasible chain lower bound");
     bound+=free[i]->score;
   }
   if(bound>=old)return;
   vector<int> order(k);iota(order.begin(),order.end(),0);
   int best=old,failed=-1,pinch=-1;
   for(int trial=0;trial<8;trial++){
     if(trial==1 || trial==4)stable_sort(order.begin(),order.end(),[&](int i,int j){
       int aGain=a.trees[ids[i]]->score-free[i]->score;
       int bGain=a.trees[ids[j]]->score-free[j]->score;
       return trial==1?aGain<bGain:aGain>bGain;
     });
     else if(trial>=2){
       if(failed>=0 && pinch>=0 && trial%3!=0){
         // Give the failed tree priority over the earlier tree that occupied
         // most cells on its relaxed optimum, keeping all other priorities.
         auto lo=find(order.begin(),order.end(),pinch),hi=find(order.begin(),order.end(),failed);
         rotate(lo,hi,hi+1);
       }else shuffle(order.begin(),order.end(),rng);
     }
     int floor=bound;failed=pinch=-1;stamp=++banStamp;
     for(int i:order){
       Ptr tree=free[i];
       if(!chainFits(tree,stamp)){
         tree=chainShortest(ids[i],best-1-floor+free[i]->score,stamp);
         if(!tree){
           failed=i;array<int,20> conflicts{};
           for(auto [v,p]:free[i]->edges)if(groupBan[v]==stamp)++conflicts[chainOwner[v]];
           pinch=max_element(conflicts.begin(),conflicts.begin()+k)-conflicts.begin();
           if(!conflicts[pinch])pinch=-1;
           break;
         }
       }
       floor+=tree->score-free[i]->score;
       chosen[i]=tree;
       for(auto [v,p]:tree->edges){groupBan[v]=stamp;search.reserve(v,stamp);chainOwner[v]=i;}
     }
     if(failed<0 && floor<best){
       best=floor;winner=chosen;if(best==bound)break;
     }
   }
   if(winner.empty())return;
   for(int n:ids)a.remove(n);
   for(int i=0;i<k;i++)a.put(ids[i],winner[i]);
   edits.push_back({ids,std::move(winner)});
 }

};
}

void chainFinish(Layout& board,int threads,int epochs){
  const int perWorker=max(1,N/4);
  vector<vector<ChainEdit>> proposals(threads);
  ChainGeometry geometry(threads);
  #pragma omp parallel num_threads(threads)
  {
    int id=omp_get_thread_num();
    ChainWorker w(uint32_t(masterSeed)+uint32_t(id+1)*2654435761u,geometry);
    for(int e=0;e<epochs;e++){
      loadSnapshot(w.a,board.trees);w.search.snapshot(w.a);
      proposals[id].clear();
      for(int i=0;i<perWorker;i++)w.propose(proposals[id]);
      #pragma omp barrier
      #pragma omp single
      {
        vector<bool> in(N);
        for(const auto& row:proposals)for(const auto& edit:row){
          int credit=0;bool fits=true;
          for(size_t i=0;i<edit.ids.size();i++){
            int n=edit.ids[i];in[n]=true;credit+=board.trees[n]->score-edit.trees[i]->score;
          }
          if(credit>0)for(auto& tree:edit.trees)for(auto [v,p]:tree->edges){
            int m=board.owner[v];if(m>=0 && !in[m])fits=false;
          }
          if(credit>0 && fits){
            for(int n:edit.ids)board.remove(n);
            for(size_t i=0;i<edit.ids.size();i++)board.put(edit.ids[i],edit.trees[i]);
          }
          for(int n:edit.ids)in[n]=false;
        }
      }
    }
  }
  // Match the parent-first breadth-first ordering used when a saved layout
  // is re-rooted by the diagnostic reader. No edge or score changes.
  vector<vector<int>> children(V);
  for(const auto& t:board.trees)for(auto [v,p]:t->edges)if(p>=0)children[p].push_back(v);
  for(int n=0;n<N;n++){
    auto t=make_shared<Tree>(*board.trees[n]);
    t->edges.clear();t->edges.emplace_back(nets[n].root,-1);
    for(size_t i=0;i<t->edges.size();i++){
      int u=t->edges[i].first;
      for(int v:children[u])t->edges.emplace_back(v,u);
    }
    board.remove(n);board.put(n,t);
  }
}
}
