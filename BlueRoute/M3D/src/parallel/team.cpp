// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/core/geometry.hpp"
#include "routing/core/layout.hpp"
#include "routing/core/verify.hpp"
#include "routing/parallel/incumbent.hpp"
#include "routing/parallel/team.hpp"
#include "routing/parallel/worker.hpp"
#include "routing/schedule/clock.hpp"
#include "routing/schedule/trace.hpp"

namespace routing {

void Snapshot::save(const Layout &layout,bool force){
    if(!force && seconds()<next && layout.score>=incumbent.score)return;
    next=seconds()+0.75;
    if(layout.score<score && checkedRoute(layout)){
      score=layout.score; trees=layout.trees;
    }
  }

void loadSnapshot(Layout &layout,const vector<Ptr> &trees){
  workClock.units+=V/16;layout=Layout();
  for(int n=0;n<N;n++)layout.put(n,trees[n]);
}

void verifyOrRestore(Team &state){
  if(checkedRoute(*state.best) && state.best->score<=state.verified.score){
    state.verified.trees=state.best->trees;
    state.verified.score=state.best->score;
  }else{
    loadSnapshot(*state.best,state.verified.trees);
  }
}

void sync(Worker &w){
  vector<Ptr> snapshot;
  {lock_guard guard(team->lock);snapshot=team->best->trees;}
  vector<int> diff;
  for(int n=0;n<N;n++)if(w.a.trees[n]!=snapshot[n]){w.a.remove(n);diff.push_back(n);}
  for(int n:diff)w.a.put(n,snapshot[n]);
  tlog(5,w.a.score,diff.size());
}

std::atomic<long long> phGain[32],phCount[32];
void phReport(){if(!getenv("MOVESTATS"))return;for(int i=0;i<32;i++)if(phCount[i])fprintf(stderr,"PHASE stage=%d published=%lld gain=%lld\n",i,phCount[i].load(),phGain[i].load());}
bool publish(Worker &w){
  if(w.a.score<incumbent.score)checkedRoute(w.a);
  lock_guard guard(team->lock);
  for(int n:w.modified)if(w.original[n]!=team->best->trees[n])return false;
  for(int n:w.modified)for(auto [v,p]:w.a.trees[n]->edges){
    int o=team->best->owner[v];
    if(o>=0 && o!=n && find(w.modified.begin(),w.modified.end(),o)==w.modified.end())return false;
  }
  int phBefore=team->best->score;
  for(int n:w.modified)team->best->remove(n);
  for(int n:w.modified)team->best->put(n,w.a.trees[n]);
  {extern std::atomic<long long> phGain[32],phCount[32]; int g=phBefore-team->best->score; if(tStage>=0&&tStage<32){phGain[tStage]+=g;phCount[tStage]++;}}
  ++team->accepted;team->verified.save(*team->best);return true;
}

} // namespace routing
