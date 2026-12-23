// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/refine/forest_trial.hpp"
#include "routing/config/config.hpp"
#include "routing/core/geometry.hpp"
#include "routing/core/layout.hpp"
#include "routing/core/math.hpp"
#include "routing/core/verify.hpp"
#include "routing/parallel/incumbent.hpp"
#include "routing/parallel/team.hpp"
#include "routing/parallel/worker.hpp"
#include "routing/refine/anneal.hpp"
#include "routing/refine/crossover.hpp"
#include "routing/refine/descent.hpp"
#include "routing/refine/transplant.hpp"
#include "routing/refine/weave.hpp"
#include "routing/schedule/clock.hpp"
#include "routing/search/cut.hpp"

namespace routing {

RouteDistance distanceFrom(const Layout& a,const Layout& b){
  RouteDistance diff;
  vector<char> changed(N);
  for(int v=0;v<V;v++){
    int x=a.owner[v],y=b.owner[v];
    if(x!=y){
      ++diff.cells;
      if(x>=0)changed[x]=true;
      if(y>=0)changed[y]=true;
    }else if(x>=0 && a.parent[v]!=b.parent[v])changed[x]=true;
  }
  diff.nets=count(changed.begin(),changed.end(),true);
  return diff;
}

vector<Ptr> readFamily(Team &family){
  lock_guard guard(family.lock);
  return family.verified.trees;
}

vector<Ptr> readChampion(){

  return incumbent.trees;
}

// Only trees actually intersecting the imported trees need repair. Each
// temporary shortest-path search treats all installed cells as hard obstacles.
bool placeGroup(Transplant &x,const vector<Ptr>&donor,const vector<int>&group,int &repairs){
  auto &a=x.a;auto &w=x.w;
  vector<int> border;
  for(int n:group){w.save(n);a.remove(n);}
  for(int n:group)for(auto [v,p]:donor[n]->edges){
    int m=a.owner[v];if(m<0)continue;
    w.save(m);a.remove(m);border.push_back(m);
  }
  if(group.size()+border.size()>size_t(max(3,min(N-1,config.LOCALCAP)))){
    w.rollback();return false;
  }
  for(int n:group)a.put(n,donor[n]);
  shuffle(border.begin(),border.end(),w.rng);
  for(int m:border){
    bool free=true;for(auto [v,p]:donor[m]->edges)if(a.owner[v]>=0){free=false;break;}
    Ptr fixed;
    if(free)fixed=donor[m];
    else{
      fixed=x.trace(m,w.original[m],donor[m],2,-1,false);
      if(!fixed)fixed=x.trace(m,w.original[m],donor[m],6,-1,false);
    }
    if(!fixed){w.rollback();return false;}
    a.put(m,fixed);
  }
  repairs+=border.size();w.forget();return true;
}

// Each net has three states. Choosing B requires its own A tree and all
// intersected A trees to be absent. An absent tree without its B replacement
// enters the small repair set. Maximum closure solves this labeling exactly.
bool separatedMix(Transplant &x,const Layout &from,const Layout &to,int penalty,
                  int offset,int strength,int axis,int &repairCount,double until){
  Worker &w=x.w;
  auto old=from.trees;auto donor=to.trees;
  CutGraph graph(2*N+2);
  auto weight=[&](int node,int gain){
    if(gain>0)graph.edge(0,node,gain);else if(gain<0)graph.edge(node,1,-gain);
  };
  const int infinity=100000000;
  vector<int> marked(N,-1);
  int split=axis%2?H:W;
  int sign=axis<2?1:-1;
  for(int n=0;n<N;n++){
    int drop=2+2*n,take=drop+1;
    auto a=old[n],b=donor[n];
    if(a==b){graph.edge(drop,1,infinity);graph.edge(take,1,infinity);continue;}
    long long coordinate=0;
    for(auto [v,p]:b->edges)coordinate+=(axis%2?py[v]:px[v]);
    int center=coordinate/b->edges.size();
    int prefer=offset+sign*strength*(2*center+1-split)/max(1,split);
    int repair=min(a->score,b->score)+penalty;
    weight(drop,a->score-repair);weight(take,repair-b->score+prefer);
    graph.edge(take,drop,infinity);
    for(auto [v,p]:b->edges){
      int other=from.owner[v];
      if(other>=0 && other!=n && marked[other]!=n){
        graph.edge(take,2+other*2,infinity);marked[other]=n;
      }
    }
  }
  graph.solve();
  vector<int> loose,installed;auto anchor=old;
  for(int n=0;n<N;n++)if(graph.level[2+2*n]>=0){
    if(graph.level[3+2*n]>=0){anchor[n]=donor[n];installed.push_back(n);}
    else{anchor[n].reset();loose.push_back(n);}
  }
  if(installed.empty() || installed.size()+loose.size()>=size_t(N) ||
     loose.size()>size_t(max(0,min(N/4,config.SEAMCAP))))return false;
  if(loose.empty() && treeTotal(anchor)==to.score)return false;
  auto &a=w.a; // The new board inherits each fixed route verbatim.
  auto reset=[&](){
    for(int n=0;n<N;n++)if(a.trees[n]!=anchor[n])a.remove(n);
    for(int n=0;n<N;n++)if(anchor[n] && !a.trees[n])a.put(n,anchor[n]);
  };
  reset();
  if(loose.empty())return true;
  vector<Ptr> best;int bestScore=1000000000;
  auto freeTree=[&](const Ptr &t){for(auto [v,p]:t->edges)if(a.owner[v]>=0)return false;return true;};
  for(int pass=0;pass<config.SEAMORDERS && seconds()<until;pass++){
    reset();shuffle(loose.begin(),loose.end(),w.rng);
    if(pass==0)stable_sort(loose.begin(),loose.end(),[&](int i,int j){return min(old[i]->score,donor[i]->score)>min(old[j]->score,donor[j]->score);});
    bool feasible=true;
    for(int n:loose){
      Ptr route;
      if(freeTree(old[n]))route=old[n];
      if(freeTree(donor[n]) && (!route || donor[n]->score<route->score))route=donor[n];
      auto t=x.trace(n,old[n],donor[n],2+min(pass,3),-1,false);
      if(!t && !route)t=x.trace(n,old[n],donor[n],7,-1,false);
      if(t && (!route || t->score<=route->score))route=t;
      if(!route){feasible=false;break;}
      a.put(n,route);
    }
    if(feasible && a.score<bestScore){best=a.trees;bestScore=a.score;}
  }
  if(best.empty()){restoreTrees(a,old);return false;}
  restoreTrees(a,best);repairCount+=loose.size();return true;
}

  // The fixed entry and each outgoing boundary edge preserve root distance
  // accounting for every downstream sink. Internal forks may move freely.
bool PortRepair::repair(const CrossoverWindow &box,vector<int> netsToMove,double stop){
    auto &a=w.a;vector<PortComponent> parts;
    vector<Edges> edges(netsToMove.size());int iNet=0;
    ++proposal;changed=false;
    auto setOwner=[&](int v,int owner){occupancyStamp[v]=proposal;occupied[v]=owner;};
    auto owner=[&](int v){return occupancyStamp[v]==proposal?occupied[v]:(a.owner[v]<0?-1:-2);};
    for(int n:netsToMove){
      for(auto [v,p]:a.trees[n]->edges){
        if(!box.inside(v)){
          edges[iNet].emplace_back(v,p);
          if(p>=0 && box.inside(p))parts[component[p]].ends.push_back(p);
        }else{
          if(p<0 || !box.inside(p)){component[v]=parts.size();parts.push_back({iNet,v,p,{}});}
          else component[v]=component[p];
          if(terminal[v]==n)parts[component[v]].ends.push_back(v);
          setOwner(v,-1);
        }
      }
      ++iNet;
    }
    if(parts.empty())return false;
    vector<int> order(parts.size());iota(order.begin(),order.end(),0);shuffle(order.begin(),order.end(),w.rng);
    for(int j:order){
      auto &part=parts[j];setOwner(part.head,j);
      sort(part.ends.begin(),part.ends.end());part.ends.erase(unique(part.ends.begin(),part.ends.end()),part.ends.end());
      for(int t:part.ends)setOwner(t,j);
    }
    int prefer=config.GUIDEFEE?w.rnd(config.GUIDEFEE+1):0;
    int scale=prefer?8:1;
    for(int j:order){
      if(seconds()>stop)return false;
      auto &s=parts[j];int n=netsToMove[s.net];++epoch;
      int xmin=W,xmax=-1,ymin=H,ymax=-1;
      for(int t:s.ends){terminalTag[t]=epoch;xmin=min(xmin,px[t]);xmax=max(xmax,px[t]);ymin=min(ymin,py[t]);ymax=max(ymax,py[t]);}
      parent[s.head]=s.entry;joined[s.head]=epoch;
      auto &e=edges[s.net];e.emplace_back(s.head,s.entry);
      int left=s.ends.size();
      auto h=[&](int v){
        if(s.ends.size()==1)return scale*lower(v,s.ends[0]);
        return scale*(*min_element(ld.begin(),ld.end()))*(max({0,xmin-px[v],px[v]-xmax})+max({0,ymin-py[v],py[v]-ymax}));
      };
      auto &q=w.q;q.reset();q.push(s.head,-1,0,left?h(s.head):0);int rot=w.rnd(6);
      while(left){
        int u=q.pop();if(u<0)return false;
        if(terminalTag[u]==epoch && --left==0)break;
        int deferred[6],count=0;
        for(int k=0;k<6;k++){
          int v=adj[u][(k+rot)%6];
          if(v<0 || !box.inside(v) || q.closed[v]==q.epoch ||
             (owner(v)!=-1 && owner(v)!=j) || (pin[v]>=0 && pin[v]!=n))continue;
          if(donor.owner[v]==n){deferred[count++]=v;continue;}
          q.push(v,u,q.d[u]+scale*delay(u,v)+prefer,h(v));
        }
        for(int i=0;i<count;i++){int v=deferred[i];q.push(v,u,q.d[u]+scale*delay(u,v),h(v));}
      }
      for(int t:s.ends)for(int v=t;joined[v]!=epoch;v=q.par[v]){
        int p=q.par[v];if(p<0)return false;
        joined[v]=epoch;setOwner(v,j);e.emplace_back(v,p);
      }
    }
    vector<Ptr> routes;
    for(size_t i=0;i<netsToMove.size();i++){
      int n=netsToMove[i],root=nets[n].root;++epoch;
      for(auto [v,p]:edges[i]){joined[v]=epoch;parent[v]=p;}
      auto t=make_shared<Tree>();t->edges.emplace_back(root,-1);depth[root]=0;
      for(size_t k=0;k<t->edges.size();k++){
        int u=t->edges[k].first;if(terminal[u]==n)t->score+=depth[u];
        for(int v:adj[u])if(v>=0 && joined[v]==epoch && parent[v]==u){
          t->edges.emplace_back(v,u);depth[v]=depth[u]+delay(u,v);t->space+=spaceCost(u,v);
        }
      }
      if(t->edges.size()!=edges[i].size())return false;
      const auto &old=a.trees[n];bool same=t->edges.size()==old->edges.size();
      if(same)for(auto [v,p]:t->edges)if(a.owner[v]!=n || a.parent[v]!=p){same=false;break;}
      if(same)routes.push_back(old);else{changed=true;routes.push_back(move(t));}
    }
    if(!changed)return true;
    for(int n:netsToMove)a.remove(n);
    for(size_t i=0;i<routes.size();i++)a.put(netsToMove[i],routes[i]);
    return true;
  }

CrossoverWindow chooseWindow(Worker &w,const Layout &a,const Layout &b,bool regional,int id){
  int nominal=config.PORTSIDE,samples=config.PORTSAMPLES;
  auto draw=[&](){
    int side=nominal;
    if(samples>1)side+=w.rnd(17)-8;
    side=clamp(gridLength(side),min({4,W,H}),min(W,H));
    int x=w.rnd(max(1,W-side+1)),y=w.rnd(max(1,H-side+1));
    CrossoverWindow box{x,min(W-1,x+side-1),y,min(H-1,y+side-1)};
    if(!regional){if(w.rnd(2)){box.x0=0;box.x1=W-1;}else{box.y0=0;box.y1=H-1;}}
    return box;
  };
  auto best=draw();++crossoverCounters->windowStats[id].windows;
  if(samples<=1 || w.rnd(100)>=config.TARGETWINDOW)return best;
  ++crossoverCounters->windowStats[id].targets;
  int stride=W+1;vector<int> gains(stride*(H+1)),edge(stride*(H+1));
  for(int v=0;v<V;v++){
    int xy=(py[v]+1)*stride+px[v]+1;
    int na=a.owner[v],nb=b.owner[v];
    if(na>=0 && a.parent[v]>=0)gains[xy]+=a.load[v]*delay(v,a.parent[v]);
    if(nb>=0 && b.parent[v]>=0)gains[xy]-=b.load[v]*delay(v,b.parent[v]);
    if(na!=nb)edge[xy]++;
  }
  for(int y=1;y<=H;y++)for(int x=1;x<=W;x++){
    int i=y*stride+x;gains[i]+=gains[i-1]+gains[i-stride]-gains[i-stride-1];
    edge[i]+=edge[i-1]+edge[i-stride]-edge[i-stride-1];
  }
  auto sum=[&](const vector<int> &p,int x,int y,int xx,int yy){
    if(xx<x || yy<y)return 0;
    return p[(yy+1)*stride+xx+1]-p[y*stride+xx+1]-p[(yy+1)*stride+x]+p[y*stride+x];
  };
  int record=INT32_MIN;
  for(int j=0;j<samples;j++){
    auto z=j?draw():best;
    int all=sum(edge,z.x0,z.y0,z.x1,z.y1),inside=sum(edge,z.x0+1,z.y0+1,z.x1-1,z.y1-1);
    int value=sum(gains,z.x0,z.y0,z.x1,z.y1)-config.PORTSEAM*(all-inside)+w.rnd(220);
    if(value>record){best=z;record=value;}
  }
  return best;
}

void pathChild(Worker &w,vector<Ptr> base,vector<Ptr> donor,bool regional,double end,int id,bool landing){
  auto &s=crossoverCounters->linkData[id][regional];double begin=seconds();

  if(!landing && id%3!=0 && config.ELITESTART)base=readChampion();
  if(base.empty() || donor.empty())return;
  auto& middle=w.crossoverMiddle;
  if(!landing && !middle.empty() && w.rnd(100)<config.MIDDLEPCT){
    if(treeTotal(middle)<treeTotal(donor)+350)donor=middle;
  }
  Layout start,goal;loadSnapshot(start,base);loadSnapshot(goal,donor);
  auto parents=distanceFrom(start,goal);
  if(parents.nets<(landing?2:max(3,N/10)))return;
  ++s.trials;s.minParents=min(s.minParents,parents.nets);s.maxParents=max(s.maxParents,parents.nets);
  s.parentSum+=parents.nets;s.pcells+=parents.cells;
  int parentBest=min(start.score,goal.score);
  w.forget();restoreTrees(w.a,base);w.building=false;
  Transplant x(w);x.exactRepair=true;
  vector<Ptr> best=base,rawBest;
  int rawScore=1000000000,bestScore=start.score;
  auto consider=[&](const vector<Ptr>&candidate){
    int score=treeTotal(candidate);
    if(score>=bestScore)return;
    Layout tested;loadSnapshot(tested,candidate);
    if(checkedRoute(tested)){best=candidate;bestScore=score;}
  };
  int steps=0;
  auto mix=[&](){
    vector<Ptr> result;
    if(weave(base,w.a.trees,result)>0)consider(result);
    if(weave(donor,w.a.trees,result)>0)consider(result);
  };
  double until=min(end,begin+.001*config.LINKMS);
  PortRepair patch(w,goal);
  auto box=chooseWindow(w,start,goal,regional,id);
  vector<int> eligible;for(int n=0;n<N;n++){
    for(auto [v,p]:donor[n]->edges)if(box.inside(v)){eligible.push_back(n);break;}
  }
  int temperature=config.PORTHEAT;
  for(int it=0;!eligible.empty() && seconds()<until;it++){
    int n=eligible[w.rnd(eligible.size())];
    if(w.rnd(3))for(int j=0;j<5;j++){int m=eligible[w.rnd(eligible.size())];
      if(w.a.trees[m]->score-donor[m]->score>w.a.trees[n]->score-donor[n]->score)n=m;}
    vector<int> hits(N);
    for(auto [v,p]:donor[n]->edges)if(box.inside(v)){
      int o=w.a.owner[v];if(o>=0 && o!=n)hits[o]+=3;
      for(int u:adj[v])if(u>=0 && w.a.owner[u]>=0 && w.a.owner[u]!=n)hits[w.a.owner[u]]++;
    }
    vector<pair<int,int>> conflicts;
    for(int i=0;i<N;i++)if(hits[i])conflicts.emplace_back(-hits[i]*(1+w.rnd(6)),i);
    sort(conflicts.begin(),conflicts.end());
    vector<int> group{n};int cap=min<int>(conflicts.size(),1+w.rnd(max(1,config.PORTGROUP)));
    for(int i=0;i<cap;i++)group.push_back(conflicts[i].second);
    if(group.size()>=size_t(N))continue;
    ForestTrial trial(w.a);
    if(!patch.repair(box,group,until)){++s.failed;continue;}
    if(!patch.changed)continue;
    int delta=trial.delta();
    if(delta>0 && (temperature<=0 || generate_canonical<double,32>(w.rng)>=routeExp(-double(delta)/temperature))){
      trial.applyIf(false,restoreTrees);continue;
    }
    if(!trial.applyIf(checkedRoute(w.a),restoreTrees)){++s.failed;continue;}
    ++steps;++s.placements;s.repairs+=group.size()-1;
    if(w.a.score<rawScore){rawBest=w.a.trees;rawScore=w.a.score;}
    if(steps%8==1){
      auto traveled=distanceFrom(start,w.a);
      s.farNets=max(s.farNets,traveled.nets);s.farCells=max(s.farCells,traveled.cells);
      mix();
      if(traveled.nets>parents.nets/4 && distanceFrom(goal,w.a).nets>parents.nets/4 &&
         (middle.empty() || w.a.score<treeTotal(middle) || !w.rnd(6)))middle=w.a.trees;
    }
  }
  if(!steps){s.linkTime+=seconds()-begin;return;}
  auto far=distanceFrom(start,w.a);s.farNets=max(s.farNets,far.nets);s.farCells=max(s.farCells,far.cells);
  mix();consider(rawBest);
  if(rawScore<parentBest){++s.rawWins;s.rawGain=max(s.rawGain,parentBest-rawScore);}
  if(bestScore<parentBest){++s.mixWins;s.mixGain=max(s.mixGain,parentBest-bestScore);}
  s.linkTime+=seconds()-begin;
  // Some workers refine a genuinely distant intermediate even when its
  // score is worse than either parent. Other workers refine the best mix.
  double polish=seconds();
  if(id%4 || regional)restoreTrees(w.a,best);
  refine(w,min(end,polish+.001*config.CHILDMS),true);
  s.refineTime+=seconds()-polish;
  if(w.a.score<bestScore && checkedRoute(w.a)){bestScore=w.a.score;best=w.a.trees;}
  if(bestScore<parentBest){
    Layout witness;loadSnapshot(witness,best);
    auto da=distanceFrom(start,witness),db=distanceFrom(goal,witness);
    if(min(da.nets,db.nets)>=max(3,N/4)){
      ++s.distantWin;int gain=parentBest-bestScore;
      if(gain>s.distantGain){s.distantGain=gain;s.distantA=start.score;s.distantB=goal.score;s.distantChild=bestScore;s.distantN=da.nets;s.distantM=db.nets;s.distantCells=da.cells;}
    }
    ++s.finishWins;int gain=parentBest-bestScore;
    if(gain>s.finishGain){
      s.finishGain=gain;s.bestA=start.score;s.bestB=goal.score;s.bestChild=bestScore;
      Layout child;loadSnapshot(child,best);auto d=distanceFrom(start,child);s.bestNets=d.nets;s.bestCells=d.cells;
    }
  }
  restoreTrees(w.a,best);recombine(w,false);
}

} // namespace routing
