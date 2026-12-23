// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
// Exact marginal value of removing one obstacle tree. All probes read the
// same occupancy. Only a strictly improving, legal transaction is committed.
#include "routing/refine/make_room.hpp"
#include "routing/core/verify.hpp"
#include <map>

namespace routing::room {
namespace {
constexpr int infinity=INT_MAX/4;
struct Labels {
  vector<int> dist=vector<int>(V), parent=vector<int>(V), stamp=vector<int>(V);
  unsigned epoch=1;
  void clear(){++epoch;if(epoch>INT_MAX){fill(stamp.begin(),stamp.end(),0);epoch=1;}}
  int get(int v)const{return stamp[v]==int(epoch)?dist[v]:infinity;}
  void put(int v,int d,int p){stamp[v]=epoch;dist[v]=d;parent[v]=p;}
};
// Bucket by the primary A* key, and heapify a bucket only if the search
// actually reaches it. At equal priority the old tuple picked the largest
// depth, then the smallest vertex. Those two keys fit in one unsigned word.
struct ExactQueue {
  vector<vector<uint64_t>> levels;
  int low=INT_MAX, high=-1, live=-1;
  void reset(){
    for(int k=low;k<=high;++k)levels[k].clear();
    low=INT_MAX;high=live=-1;
  }
  void push(int f,int g,int v){
    if(size_t(f)>=levels.size())levels.resize(f+1);
    uint64_t key=(uint64_t(UINT32_MAX-uint32_t(g))<<32)|uint32_t(v);
    auto& bucket=levels[f];bucket.push_back(key);
    if(f==live)push_heap(bucket.begin(),bucket.end(),greater<uint64_t>());
    low=min(low,f);high=max(high,f);
  }
  bool pop(int& v,int& g){
    while(low<=high && levels[low].empty())++low;
    if(low>high)return false;
    auto& bucket=levels[low];
    if(live!=low){make_heap(bucket.begin(),bucket.end(),greater<uint64_t>());live=low;}
    pop_heap(bucket.begin(),bucket.end(),greater<uint64_t>());
    uint64_t key=bucket.back();bucket.pop_back();
    v=int(uint32_t(key));g=int(UINT32_MAX-uint32_t(key>>32));return true;
  }
};
struct HeapQueue {
  using Entry=tuple<int,int,int>;
  priority_queue<Entry,vector<Entry>,greater<Entry>> entries;
  void reset(){entries={};}
  void push(int f,int g,int v){entries.emplace(f,-g,v);}
  bool pop(int& v,int& g){
    if(entries.empty())return false;
    auto [f,neg,site]=entries.top();entries.pop();v=site;g=-neg;return true;
  }
};
struct Scratch {
  Labels base,opened,astar;
  ExactQueue exactQueue;
  vector<int> ban=vector<int>(V),mark=vector<int>(V);
  int banId=0,markId=0;
  vector<vector<int>> buckets;
  int low=0,high=-1;
  long long pops=0;
  void clearQueue(){low=infinity;high=-1;}
  void push(int v,int d){
    if(d>=int(buckets.size()))buckets.resize(d+32);
    buckets[d].push_back(v);low=min(low,d);high=max(high,d);
  }
  int pop(){
    while(low<=high && buckets[low].empty())++low;
    if(low>high)return -1;
    int v=buckets[low].back();buckets[low].pop_back();return v;
  }
};
struct Wish {int net,gain;Ptr tree;};
struct Plan {
  int donor=-1,gross=0,price=0;
  vector<Wish> wishes;
  Ptr route;
  vector<int> pledged;
  int forecast()const{return gross-price;}
};
struct Stats {
  long long audited=0,rootTried=0,rootPred=0,rootActual=0,rootPositive=0,rootWins=0;
  long long donors=0,pairs=0,base=0,positive=0,options=0,ranked=0,accepted=0;
  long long beneficiaries=0,uphill=0,ties=0,prices=0,saved=0,chainProbes=0,chainStages=0,chainKept=0;
  long long predicted=0,realised=0,compared=0;
  map<pair<int,int>,long long> distribution;
  map<int,long long> predHist,realHist;
  vector<int> donorIDs,benefitIDs;
};
Stats stats[16];
Stats& counters(){return stats[omp_get_thread_num()];}
thread_local unique_ptr<Scratch> scratch;
Scratch& mem(){if(!scratch)scratch=make_unique<Scratch>();return *scratch;}
bool accessible(const Layout& a,int n,int v,int free){
  return (pin[v]<0 || pin[v]==n) &&
      (a.owner[v]<0 || a.owner[v]==n || a.owner[v]==free);
}
// The incumbent paths bound every sink's distance. Every prefix of a
// strictly better path is inside at least one of these delay ellipsoids.
void wave(const Layout& a,int n,int donor){
  auto& s=mem();auto& orig=s.base;
  auto& dest=donor<0?orig:s.opened;
  dest.clear();s.clearQueue();
  auto viable=[&](int v,int d){
    for(int t:nets[n].sink)if(d+lower(v,t)<=a.depth[t])return true;
    return false;
  };
  auto relax=[&](int v,int d,int parent){
    if(d>=dest.get(v) || (donor>=0 && d>=orig.get(v)) || !viable(v,d))return;
    dest.put(v,d,parent);s.push(v,d);
  };
  if(donor<0)relax(nets[n].root,0,-1);
  else{
    // Only new arcs entering a released site can lower old shortest labels.
    for(auto [v,p]:a.trees[donor]->edges)if(pin[v]<0){
      for(int u:adj[v])if(u>=0 && orig.get(u)<infinity)
        relax(v,orig.dist[u]+delay(u,v),u);
    }
  }
  for(int u;(u=s.pop())>=0;){
    if(dest.dist[u]!=s.low)continue;
    ++s.pops;
    for(int v:adj[u])if(v>=0 && accessible(a,n,v,donor))
      relax(v,dest.dist[u]+delay(u,v),u);
  }
}
template<class Parent>
Ptr buildTree(int n,const Parent& parent){
  auto& s=mem();++s.markId;
  auto out=make_shared<Tree>();
  int root=nets[n].root;s.mark[root]=s.markId;out->edges.emplace_back(root,-1);
  vector<int> path;
  for(int t:nets[n].sink){
    path.clear();int u=t;
    while(s.mark[u]!=s.markId){path.push_back(u);s.mark[u]=s.markId;u=parent(u);}
    for(auto it=path.rbegin();it!=path.rend();++it){
      int v=*it;out->edges.emplace_back(v,u);out->space+=spaceCost(u,v);u=v;
    }
  }
  out->score=treeDelay(routingCase,n,out->edges,s.astar.dist);
  return out;
}
// Exact single-tree reroute against a concrete set of excluded sites. A*
// per sink lets a forced donor detour outside the old delay ellipsoids.
template<class Queue>
Ptr exactSearch(const Layout& a,int n,int freed,Queue& q){
  auto& s=mem();auto& labels=s.astar;
  vector<pair<int,int>> parents;
  const int root=nets[n].root;
  for(int t:nets[n].sink){
    q.reset();
    labels.clear();labels.put(root,0,-1);q.push(lower(root,t),0,root);
    bool reached=false;
    int u,g;
    while(q.pop(u,g)){
      if(g!=labels.get(u))continue;
      if(u==t){reached=true;break;}
      ++s.pops;
      for(int v:adj[u])if(v>=0 && s.ban[v]!=s.banId && accessible(a,n,v,freed)){
        int d=g+delay(u,v);
        if(d<labels.get(v)){labels.put(v,d,u);q.push(d+lower(v,t),d,v);}
      }
    }
    if(!reached)return {};
    for(int u=t;u!=root;u=labels.parent[u])parents.emplace_back(u,labels.parent[u]);
  }
  // All source distances are exact, so equal-length prefixes can be spliced.
  for(auto [v,p]:parents)labels.parent[v]=p;
  return buildTree(n,[&](int v){return labels.parent[v];});
}
Ptr exact(const Layout& a,int n,int freed=-1){
  // Avoid a large sparse bucket table when the input has unusually high costs.
  // A shortest simple path and one tentative edge cost at most V*maxEdge.
  int edge=max(via,*max_element(ld.begin(),ld.end()));
  if(int64_t(V)*edge+int64_t(W+H+L)*edge<2000000)
    return exactSearch(a,n,freed,mem().exactQueue);
  HeapQueue heap;return exactSearch(a,n,freed,heap);
}
vector<Plan> estimate(const Layout& a,const vector<int>& donors,const vector<int>& excluded={}){
  auto& s=mem();auto& st=counters();
  vector<Plan> plans(donors.size());
  vector<vector<int>> interested(N);
  for(int i=0;i<int(donors.size());i++){
    int d=donors[i];plans[i].donor=d;++st.donors;
    vector<bool> adjacent(N);
    for(auto [v,p]:a.trees[d]->edges)if(pin[v]<0)
      for(int u:adj[v])if(u>=0 && a.owner[u]>=0)adjacent[a.owner[u]]=true;
    for(int n=0;n<N;n++)if(n!=d && adjacent[n] && find(excluded.begin(),excluded.end(),n)==excluded.end())
      interested[n].push_back(i);
  }
  for(int n=0;n<N;n++)if(!interested[n].empty()){
    // Cache baseline labels once for every donor touching this neighbour.
    wave(a,n,-1);++st.base;
    for(int i:interested[n]){
      ++st.pairs;auto& p=plans[i];
      wave(a,n,p.donor);
      int gain=0;
      for(int t:nets[n].sink)gain+=s.base.get(t)-min(s.base.get(t),s.opened.get(t));
      if(config.ROOMAUDIT && (n*17+p.donor*13)%67==0){
        ++s.banId;
        auto fixed=exact(a,n),unblocked=exact(a,n,p.donor);
        int fixedCost=0;for(int t:nets[n].sink)fixedCost+=s.base.get(t);
        if(!fixed || !unblocked || fixed->score!=fixedCost || fixed->score-unblocked->score!=gain){
          fprintf(stderr,"ERROR donor audit d=%d n=%d base=%d gain=%d Astar=%d/%d\n",
            p.donor,n,fixedCost,gain,fixed?fixed->score:-1,unblocked?unblocked->score:-1);
          abort();
        }
        ++st.audited;
      }
      if(gain<=0)continue;
      ++st.positive;
      auto tree=buildTree(n,[&](int v){
        return s.opened.get(v)<s.base.get(v)?s.opened.parent[v]:s.base.parent[v];
      });
      p.wishes.push_back({n,gain,tree});p.gross+=gain;
    }
  }
  for(auto& p:plans)if(!p.wishes.empty()){
    stable_sort(p.wishes.begin(),p.wishes.end(),[](const Wish& x,const Wish& y){return x.gain>y.gain;});
    // Probe the union and each beneficiary separately. For each, also try
    // reserving only the intersection with the donor's original footprint.
    // These are static exclusions for this proposal, with no price history.
    for(int j=-1;j<int(p.wishes.size());j++){
      if(j==0 && p.wishes.size()==1)break;
      for(bool overlapOnly:{true,false}){
        ++s.banId;
        for(int k=0;k<int(p.wishes.size());k++)if(j<0 || j==k)
          for(auto [v,parent]:p.wishes[k].tree->edges)
            if(!overlapOnly || a.owner[v]==p.donor)s.ban[v]=s.banId;
        auto candidate=exact(a,p.donor);++st.options;
        if(!candidate)continue;
        // Credit only witnesses that this candidate lets pass through the
        // donor's former track. Other conflicts are left for realisation.
        ++s.markId;
        for(auto [v,parent]:candidate->edges)s.mark[v]=s.markId;
        int gross=0;vector<int> pledged;
        for(auto& wish:p.wishes){
          bool released=true;
          for(auto [v,parent]:wish.tree->edges)
            if((config.ROOMPACK || a.owner[v]==p.donor) && s.mark[v]==s.markId){released=false;break;}
          if(released){
            gross+=wish.gain;
            if(config.ROOMPACK){
              pledged.push_back(wish.net);
              for(auto [v,parent]:wish.tree->edges)s.mark[v]=s.markId;
            }
          }
        }
        if(!gross)continue;
        int price=candidate->score-a.trees[p.donor]->score;
        if(!p.route || gross-price>p.forecast() ||
           (gross-price==p.forecast() && price<p.price)){
          p.route=candidate;p.price=price;p.gross=gross;p.pledged=move(pledged);
        }
      }
    }
    if(p.route)++st.ranked;
  }
  plans.erase(remove_if(plans.begin(),plans.end(),[](auto& p){return !p.route;}),plans.end());
  stable_sort(plans.begin(),plans.end(),[](auto& x,auto& y){return x.forecast()>y.forecast();});
  return plans;
}
struct Edit {int n;Ptr old;};
struct Step {int price=0,gain=0;vector<int> helped;vector<Edit> edits;};
void install(Layout& a,int n,Ptr tree,Step& step){
  step.edits.push_back({n,a.trees[n]});a.remove(n);a.put(n,tree);
}
void undo(Layout& a,const Step& step){
  for(auto it=step.edits.rbegin();it!=step.edits.rend();++it){
    a.remove(it->n);a.put(it->n,it->old);
  }
}
int bin(int x){return x<0?0:x==0?1:x<=10?2:x<=50?3:4;}
Step realise(Layout& a,const Plan& plan){
  auto& s=mem();auto& stat=counters();Step step;
  const int before=a.score;
  step.price=plan.price;install(a,plan.donor,plan.route,step);
  for(auto& wish:plan.wishes){
    ++s.banId;
    // Each credited witness remains feasible. Reserve future witnesses while
    // finding this beneficiary's cheapest path, in the original gain order.
    if(config.ROOMPACK){
      bool later=false;
      for(auto& future:plan.wishes){
        if(later && find(plan.pledged.begin(),plan.pledged.end(),future.net)!=plan.pledged.end())
          for(auto [v,parent]:future.tree->edges)s.ban[v]=s.banId;
        if(future.net==wish.net)later=true;
      }
    }
    auto tree=exact(a,wish.net);
    if(tree && tree->score<a.trees[wish.net]->score){
      install(a,wish.net,tree,step);step.helped.push_back(wish.net);
    }
  }
  step.gain=before-a.score;
  if(config.ROOMPACK && step.gain<plan.forecast()){
    fprintf(stderr,"ERROR packed donor guarantee d=%d predicted=%d actual=%d price=%d\n",
      plan.donor,plan.forecast(),step.gain,plan.price);abort();
  }
  int pred=plan.forecast();++stat.compared;stat.predicted+=pred;stat.realised+=step.gain;
  ++stat.distribution[{bin(pred),bin(step.gain)}];++stat.predHist[pred];++stat.realHist[step.gain];
  return step;
}
void book(const Plan& plan,const Step& s){
  auto& st=counters();++st.accepted;st.prices+=s.price;st.saved+=s.gain;
  st.uphill+=s.price>0;st.ties+=s.price==0;st.beneficiaries+=s.helped.size();
  st.donorIDs.push_back(plan.donor);
  st.benefitIDs.insert(st.benefitIDs.end(),s.helped.begin(),s.helped.end());
}
// The second donor must be an actual beneficiary of the first. It may give
// back some of its gain if the two-hop transaction improves the initial board.
bool transact(Layout& a,const Plan& plan,vector<Edit>& journal){
  Step first=realise(a,plan);
  auto& st=counters();++st.rootTried;st.rootPred+=plan.forecast();st.rootActual+=first.gain;
  st.rootPositive+=plan.forecast()>0;st.rootWins+=first.gain>0;
  if(!first.helped.empty()){
    ++counters().chainProbes;
    vector<int> excluded=first.helped;excluded.push_back(plan.donor);
    auto next=estimate(a,first.helped,excluded);
    if(!next.empty()){
      auto& secondPlan=next.front();++counters().chainStages;
      Step second=realise(a,secondPlan);
      if(second.gain>0 && first.gain+second.gain>0){
        ++counters().chainKept;book(plan,first);book(secondPlan,second);
        journal=move(first.edits);journal.insert(journal.end(),second.edits.begin(),second.edits.end());
        return true;
      }
      undo(a,second);
    }
  }
  if(first.gain>0 && !first.helped.empty()){book(plan,first);journal=move(first.edits);return true;}
  undo(a,first);return false;
}
bool stage(Worker& w,const MoveTarget& t){
  auto& s=mem();const long long start=s.pops;
  vector<int> donors;
  int batch=min(N,max(2,int(sqrt(double(N))/5)));
  for(int k=0;k<batch;k++)donors.push_back((t.net+k)%N);
  auto plans=estimate(w.a,donors);
  vector<Edit> journal;
  for(auto& p:plans)if(transact(w.a,p,journal))break;
  workClock.units+=8*(s.pops-start)+32*batch;
  for(auto& e:journal)if(!w.original[e.n]){
    w.original[e.n]=e.old;w.modified.push_back(e.n);
  }
  return !journal.empty();
}
} // namespace

void cycle(Worker& w,double deadline){
  while(virtualTime()<deadline){
    auto trial=moves::makeRoom.propose(w,{w.rnd(N),-1,deadline});
    if(trial){if(trial.delta()<0)trial.apply();else trial.reject();}
  }
}
void reset(){
  for(auto& s:stats)s={};
  #pragma omp parallel num_threads(min(16,max(1,config.THREADS)))
  {scratch.reset();}
}
void finish(Layout& a,int threads){
  // Rank every donor on the same frozen board. Refresh remaining predictions
  // after a commit. Parallel batches only read occupancy and write indexed slots.
  vector<int> order(N);iota(order.begin(),order.end(),0);
  int batch=max(1,(N+threads-1)/threads);
  int chunks=(N+batch-1)/batch;
  for(int r=0;r<clamp(config.ROOMROUNDS,1,100);r++){
    vector<vector<Plan>> rows(chunks);
    #pragma omp parallel for num_threads(threads) schedule(static)
    for(int k=0;k<chunks;k++){
      vector<int> group(order.begin()+k*batch,order.begin()+min(N,(k+1)*batch));
      rows[k]=estimate(a,group);
    }
    vector<Plan> plans;
    for(auto& row:rows)for(auto& p:row)plans.push_back(move(p));
    stable_sort(plans.begin(),plans.end(),[](auto& x,auto& y){return x.forecast()>y.forecast();});
    // The short finish spends full transaction work on profitable forecasts
    // and a sqrt(N) sample of the highest-ranked non-positive forecasts.
    int wins=0,uncertain=0;
    for(auto& p:plans){
      if(config.ROOMFINISH==2 && p.forecast()<=0 && ++uncertain>max(1,int(sqrt(double(N)))))break;
      vector<Edit> journal;
      if(!wins)wins+=transact(a,p,journal);
      else{
        auto current=estimate(a,{p.donor});
        if(!current.empty())wins+=transact(a,current.front(),journal);
      }
    }
    if(!wins)break;
  }
}
void report(){
  Stats sum;
  for(auto& s:stats){
#define ACC(field) sum.field+=s.field
    ACC(audited);ACC(rootTried);ACC(rootPred);ACC(rootActual);ACC(rootPositive);ACC(rootWins);
    ACC(donors);ACC(pairs);ACC(base);ACC(positive);ACC(options);ACC(ranked);ACC(accepted);
    ACC(beneficiaries);ACC(uphill);ACC(ties);ACC(prices);ACC(saved);ACC(chainProbes);
    ACC(chainStages);ACC(chainKept);ACC(predicted);ACC(realised);ACC(compared);
#undef ACC
    for(auto [key,k]:s.distribution)sum.distribution[key]+=k;
    for(auto [x,k]:s.predHist)sum.predHist[x]+=k;
    for(auto [x,k]:s.realHist)sum.realHist[x]+=k;
    sum.donorIDs.insert(sum.donorIDs.end(),s.donorIDs.begin(),s.donorIDs.end());
    sum.benefitIDs.insert(sum.benefitIDs.end(),s.benefitIDs.begin(),s.benefitIDs.end());
  }
  auto uniqueCount=[](vector<int>& a){sort(a.begin(),a.end());return unique(a.begin(),a.end())-a.begin();};
  fprintf(stderr,"room donors=%lld pairs=%lld base=%lld positive=%lld options=%lld ranked=%lld accepted=%lld beneficiaries=%lld uphill=%lld neutral=%lld price=%lld saved=%lld chainProbes=%lld chainStages=%lld chainKept=%lld uniqueDonors=%ld uniqueBeneficiaries=%ld audited=%lld roots=%lld rootPred=%lld rootActual=%lld rootPositive=%lld rootWins=%lld\n",
    sum.donors,sum.pairs,sum.base,sum.positive,sum.options,sum.ranked,sum.accepted,sum.beneficiaries,sum.uphill,sum.ties,sum.prices,sum.saved,sum.chainProbes,sum.chainStages,sum.chainKept,long(uniqueCount(sum.donorIDs)),long(uniqueCount(sum.benefitIDs)),sum.audited,sum.rootTried,sum.rootPred,sum.rootActual,sum.rootPositive,sum.rootWins);
  fprintf(stderr,"roomGain compared=%lld predicted=%lld realised=%lld joint=",sum.compared,sum.predicted,sum.realised);
  for(int i=0;i<5;i++)for(int j=0;j<5;j++)fprintf(stderr,"%s%lld",i||j?",":"",sum.distribution[{i,j}]);
  fputc('\n',stderr);
  for(auto item:{make_pair("pred",&sum.predHist),make_pair("actual",&sum.realHist)}){
    fprintf(stderr,"roomHist %s",item.first);
    for(auto [value,count]:*item.second)fprintf(stderr," %d/%lld",value,count);
    fputc('\n',stderr);
  }
}
} // namespace routing::room
namespace routing {const Move moves::makeRoom{room::stage};}
