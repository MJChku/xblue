// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/core/geometry.hpp"
#include "routing/core/layout.hpp"
#include "routing/core/verify.hpp"
#include "routing/parallel/exchange.hpp"
#include "routing/parallel/incumbent.hpp"
#include "routing/parallel/team.hpp"
#include "routing/refine/weave.hpp"
#include "routing/schedule/clock.hpp"
#include "routing/schedule/trace.hpp"

namespace routing {

void offer(Team &group,const vector<Ptr> &trees){
  if(trees.empty())return;
  int score=treeTotal(trees);
  lock_guard guard(group.lock);
  if(group.best && score>=group.best->score)return;
  if(!group.best)group.best=make_unique<Layout>();
  loadSnapshot(*group.best,trees);
  group.verified.trees=trees;group.verified.score=score;
}

void Exchange::blend(Forest &best,const Forest &candidate){
    if(candidate.empty() || best==candidate)return;
    if(best.empty()){best=candidate;return;}
    Forest child;
    if(weave(best,candidate,child)>0){
      Layout trial;loadSnapshot(trial,child);
      if(checkedRoute(trial))best=move(child);
    }
    choose(best,candidate);
  }

  // Each group merges its own candidates. Different groups have disjoint
  // outputs, so these reductions can run in parallel.
void Exchange::share(vector<Team>&groups,Team &local,int id,int threads,double at,bool pool){
    int k=groups.size(),g=id%k;
    for(Team *state:{&groups[g],&local}){
      if(state->best && state->best->score<state->verified.score)
        state->verified.save(*state->best,true);
    }
    row[id]={groups[g].verified.trees,local.verified.trees,incumbent.trees};
    #pragma omp barrier
    for(int i=id;i<k;i+=threads){
      for(int j=i;j<threads;j+=k)blend(family[i],row[j].family);
    }
    if(id==0){
      for(int j=0;j<threads;j++)choose(champion,row[j].champion);
      if(pool){
        choose(elite,champion);
        for(int j=0;j<threads;j++){
          blend(elite,row[j].elite);blend(elite,row[j].champion);
        }
      }
    }
    #pragma omp barrier
    if(id==0){
      for(auto &f:family)choose(champion,f);
      choose(champion,elite);
      if(at<=11)atEleven=champion;
      if(!champion.empty() && (history.empty() || treeTotal(champion)<history.back().second))
        history.emplace_back(at,treeTotal(champion));
    }
    #pragma omp barrier
    for(int i=0;i<k;i++){
      if(family[i].empty())continue;
      install(groups[i],family[i]);
    }
    if(!champion.empty()){
      incumbent.trees=champion;incumbent.score=treeTotal(champion);
      if(pool)install(local,champion);
    }
    // Reduction and board-copy costs are measured as work but do not borrow
    // search budget from whichever physical thread performed the reduction.
    setVirtual(at);
    if(id==0 && pool)tlog(2,incumbent.score,0);
    #pragma omp barrier
  }

} // namespace routing
