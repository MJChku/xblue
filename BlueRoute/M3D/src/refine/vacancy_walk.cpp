// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/refine/walk_jobs.hpp"
#include "routing/search/walk_mask.hpp"
#include "routing/refine/walk_bound.hpp"
#include "routing/refine/walk_corridor.hpp"
#include "routing/search/walk_search.hpp"
#include "routing/refine/walk_guide.hpp"
#include "routing/refine/vacancy_repair.hpp"
#include "routing/refine/vacancy_choices.hpp"
#include "routing/refine/vacancy_wishes.hpp"
#include "routing/refine/vacancy_menu.hpp"
#include "routing/refine/anneal.hpp"
#include "routing/refine/vacancy_walk.hpp"
#include "routing/refine/move.hpp"
#include "routing/refine/weave.hpp"
#include "routing/schedule/phases.hpp"
#include "routing/parallel/incumbent.hpp"

namespace routing {
namespace {
// Pick an alternative shortest-path tree while other nets
// remain hard obstacles. A temporary ban is local to this one proposal.
bool changeTree(Worker& w, const MoveTarget& target) {
    const int n=target.net;
    const auto& old=w.a.trees[n];
    vector<int> bans;
    if(target.vertex>=0 && pin[target.vertex]<0)bans.push_back(target.vertex);
    w.groupIndex[n]=0;
    auto trial=w.groupRoute(n,bans,{},old->score+w.threshold);
    w.groupIndex[n]=-1;
    if(!trial || (trial->score==old->score && trial->edges==old->edges))return false;
    w.save(n);
    w.a.remove(n);
    w.a.put(n,trial);
    return true;
}

bool shiftBranch(Worker& w,int n,int slack,bool settle=false) {
    const auto& tree=w.a.trees[n];
    const auto& net=nets[n];
    int v=net.sink[w.rnd(net.sink.size())];
    auto potential=[&](int u){return (w.a.depth[u]-lower(u,net.root))*w.a.load[u];};
    for(int i=0;i<5;++i){
        int u=tree->edges[w.rnd(tree->edges.size())].first;
        if(potential(u)>potential(v))v=u;
    }
    if(!potential(v))return false;
    w.threshold=slack;w.share=8;w.shove=2+w.rnd(30);w.radius=3+w.rnd(9);
    w.joint=!w.rnd(3);w.recursive=!w.rnd(3);w.secondOrder=false;
    w.rotation=w.rnd(6);w.jitter=w.rnd(6);w.wrong=w.rnd(8);w.noise=w.rng();
    w.clearanceRate=0;w.groupDeadline=0;
    auto trial=moves::branch.propose(w,{n,v,0,true,0,0,false,2});
    if(!trial)return false;
    vector<int> touched;
    if(settle)touched=w.modified;
    trial.apply();
    for(int owner:touched){
        w.groupIndex[owner]=0;
        auto better=w.groupRoute(owner,{}, {},w.a.trees[owner]->score-1);
        w.groupIndex[owner]=-1;
        if(better){w.a.remove(owner);w.a.put(owner,better);}
    }
    return true;
}

void mergeWalk(Forest& best,const Forest& other) {
    Forest mixed;
    if(weave(best,other,mixed)>0)best=move(mixed);
    if(treeTotal(other)<treeTotal(best))best=other;
}

struct WalkCount { long long tried=0, changed=0, follow=0; uint64_t work=0; };

void visit(Worker& w,int n,bool perturb,WalkCount& count,vector<int>& exposed) {
    auto old=w.a.trees[n];
    int ban=-1;
    w.threshold=0;
    if(perturb && w.rnd(4)){
        ban=old->edges[w.rnd(old->edges.size())].first;
        w.threshold=2*w.rnd(13);
    }
    ++count.tried;
    auto trial=moves::vacancyWalk.propose(w,{n,ban,0});
    if(!trial)return;
    trial.apply();
    ++count.changed;
    if(!perturb)return;
    for(auto [v,p]:old->edges){
        if(w.a.owner[v]>=0)continue;
        for(int u:adj[v])if(u>=0){
            int m=w.a.owner[u];
            if(m>=0 && m!=n)exposed.push_back(m);
        }
    }
}
}

const Move moves::vacancyWalk{changeTree};

void vacancyWalk(Layout& board,int threads) {
    const bool focused=config.VACANCYWALK==13;
    const bool pool=config.VACANCYWALK>=3 && !focused;
    const int epochs=(pool || focused)?max(1,config.WORKPCT):max(1,(config.WORKPCT+1)/2);
    const int sweeps=focused?1:pool?2:3;
    VacancyMenu pooled;
    const bool replay=config.WALKFAST==5 && config.VACANCYWALK==12;
    if((config.WALKFAST==3 || replay) && config.VACANCYWALK==12)pooled.requests.resize(N);
    VacancyWishes wishes;
    const bool bank=config.VACANCYWALK==6;
    const bool persistent=config.VACANCYWALK>=7;
    const bool claims=config.VACANCYWALK==8 || config.VACANCYWALK==10 || config.VACANCYWALK==11 || config.VACANCYWALK==12;
    const bool tiles=config.VACANCYWALK==11;
    const bool branches=config.VACANCYWALK==9;
    VacancyChoices choices;
    const bool targeted=config.VACANCYWALK==4 || config.VACANCYWALK==5;
    const bool cached=config.VACANCYWALK>=5;
    Forest best=board.trees;
    vector<Forest> children(threads);
    vector<WalkCount> counts(threads);
    const bool distribute=config.VACANCYWALK==12 && config.WALKFAST==14;
    vector<int> jobOrder;
    vector<array<JobTimes,2>> jobTimes(threads);
    if(distribute){
        jobOrder.resize(N);iota(jobOrder.begin(),jobOrder.end(),0);
        vector<long long> weight(N);
        for(int n=0;n<N;++n)for(int t:nets[n].sink){
            int r=nets[n].root;
            weight[n]+=(1LL+abs(px[t]-px[r]))*(1LL+abs(py[t]-py[r]));
        }
        stable_sort(jobOrder.begin(),jobOrder.end(),[&](int a,int b){return weight[a]>weight[b];});
    }
    int initial=board.score;
    omp_set_dynamic(0);
    WalkCorridors corridors;
    if(config.WALKFAST==4 && config.VACANCYWALK==12 && !repairGrid.index.empty() &&
       size_t(N)*repairGrid.size<=128000000)corridors.allowed.resize(N);
    unique_ptr<TileGeometry> tileGeometry;
    if(config.WALKFAST==11 && config.VACANCYWALK==12)tileGeometry=make_unique<TileGeometry>(threads);
    unique_ptr<MaskGeometry> maskGeometry;
    if((config.WALKFAST>=8 && config.WALKFAST<=14) && config.VACANCYWALK==12)maskGeometry=make_unique<MaskGeometry>(threads);
    unique_ptr<WalkBounds> bounds;
    if(((config.WALKFAST>=6 && config.WALKFAST<=10) || config.WALKFAST==12 || config.WALKFAST==13 || config.WALKFAST==14) && config.VACANCYWALK==12)bounds=make_unique<WalkBounds>(board,threads);
    unique_ptr<WalkGuide> guide;
    if(config.WALKFAST==1 && config.VACANCYWALK==12)guide=make_unique<WalkGuide>(board,threads);
    #pragma omp parallel num_threads(threads)
    {
        int id=omp_get_thread_num(), teamCount=omp_get_num_threads();
        workClock={};resetWeave();
        unique_ptr<MaskSearch> masks;
        if(maskGeometry && !maskGeometry->heuristic.empty())masks=make_unique<MaskSearch>(*maskGeometry);
        if(masks && tileGeometry && !tileGeometry->tiles.empty())masks->tileWave=make_unique<TileWave>(*tileGeometry);
        maskSearch=masks.get();
        walkBounds=bounds && !bounds->physical.empty()?bounds.get():nullptr;
        walkCorridors=corridors.allowed.empty()?nullptr:&corridors;
        useMeetPath=config.WALKFAST==2 && config.VACANCYWALK==12 && !repairGrid.index.empty();
        walkGuide=guide && !guide->distance.empty()?guide.get():nullptr;
        useVacancyRepair=config.VACANCYWALK==12;
        Worker w(uint32_t(masterSeed)+id*2654435761u);
        w.building=false;
        w.a=board;
        VacancyMenu menu;
        Forest previous;
        vector<int> order(N),exposed;
        iota(order.begin(),order.end(),0);
        int priorScore=initial;
        for(int e=0;e<epochs;++e){
            restoreTrees(w.a,best);
            if(walkBounds && (config.WALKFAST==7 || config.WALKFAST==10 || config.WALKFAST==12 || config.WALKFAST==13 || config.WALKFAST==14) && w.a.score!=priorScore){
                #pragma omp for schedule(static)
                for(int n=0;n<N;++n)walkBounds->updatePhysical(w.a,n);
            }
            priorScore=w.a.score;
            if(walkCorridors){
                #pragma omp for schedule(static)
                for(int n=0;n<N;++n)corridors.update(n,*best[n]);
            }
            if(pool){
                #pragma omp single
                {
                    ++pooled.generation;
                    pooled.owner=w.a.owner;
                    fill(pooled.releaseCost.begin(),pooled.releaseCost.end(),INT_MAX);
                }
                // All private boards still share this epoch's starting trees.
                // Writes are disjoint because each old cell has a single owner.
                auto sample=[&](int n){
                    pooled.sampleNet(w,n,replay?max(4,2*L):bank?16:targeted || persistent?12:24);
                    if(targeted)wishes.probe(w,n);
                };
                if(distribute)runMenuJobs(w,jobOrder,e,1,jobTimes[id][0],sample);
                else{
                    #pragma omp for schedule(static)
                    for(int n=0;n<N;++n)sample(n);
                }
                if(targeted){
                    #pragma omp single
                    wishes.index();
                }
                if(cached){
                    if(distribute){
                        runMenuJobs(w,jobOrder,e,2,jobTimes[id][1],[&](int n){pooled.prepareOffers(w,n);});
                    }else{
                        #pragma omp for schedule(static)
                        for(int n=0;n<N;++n)pooled.prepareOffers(w,n);
                    }
                    if(claims){
                        #pragma omp single
                        pooled.indexClaims(w.a);
                    }
                }
            }
            if(persistent && !previous.empty() && (id+e)%4){
                // Preserve alternative wiring between exchanges. Import just
                // the compatible parts of the freshly published champion.
                Forest mixed;
                if(weave(previous,best,mixed)>0)previous=move(mixed);
                restoreTrees(w.a,previous);
            }
            Forest local=best;
            if(tiles){
                int cols=int(sqrt(teamCount));while(teamCount%cols)--cols;
                int rows=teamCount/cols,tile=(id+e)%teamCount;
                mt19937 shift(uint32_t(masterSeed)+uint32_t(e)*2246822519u);
                int ox=shift()%W,oy=shift()%H;
                order.clear();
                for(int n=0;n<N;++n){
                    auto& edges=w.a.trees[n]->edges;
                    if(any_of(edges.begin(),edges.end(),[&](auto edge){
                        int v=edge.first;
                        return ((px[v]+ox)%W)*cols/W==tile%cols &&
                               ((py[v]+oy)%H)*rows/H==tile/cols;
                    }))order.push_back(n);
                }
            }
            if(bank){
                #pragma omp single
                choices.build(pooled,best);
                #pragma omp for schedule(static)
                for(int n=0;n<N;++n)choices.conflicts(n);
                local=choices.walk(w,best,counts[id].tried,counts[id].changed);
            }
            const int rounds=replay?1:tiles?max(1,(N+int(order.size())/2)/max(1,int(order.size()))):sweeps;
            for(int s=0;!bank && s<rounds;++s){
                if(config.VACANCYWALK==2)menu.sample(w);
                if(branches || focused || replay)w.evaluateShoves();
                shuffle(order.begin(),order.end(),w.rng);
                int visits=0;
                for(int n:order){
                    if(config.VACANCYWALK==12 && config.WALKFAST==9 && ++visits%max(1,N/4)==0)mergeWalk(local,w.a.trees);
                    if(replay){
                        // Sample from a shuffled order on every worker. Frequent
                        // merges capture compatible gains before the walk undoes them.
                        int limit=max(1,N/2),block=max(1,int(sqrt(double(N))));
                        if(visits>=limit)break;
                        if(visits && visits%block==0)mergeWalk(local,w.a.trees);
                        ++visits;
                        int slack=(1+id%6)*max(1,via);
                        ++counts[id].tried;
                        int choice=w.rnd(12);
                        bool fit=false;
                        if(choice<3)fit=pooled.cachedExchange(w,n,slack);
                        else if(choice<5)fit=pooled.exchange(w,n,slack);
                        else if(choice==5)fit=pooled.assist(w,n,slack);
                        else if(choice<8)fit=shiftBranch(w,n,slack);
                        else{
                            exposed.clear();
                            fit=pooled.replaySample(w,n,slack,exposed);
                            if(!fit && choice==11)visit(w,n,true,counts[id],exposed);
                            if(!exposed.empty()){
                                int m=exposed[w.rnd(exposed.size())];
                                ++counts[id].follow;
                                visit(w,m,false,counts[id],exposed);
                            }
                        }
                        if(fit){++counts[id].changed;w.forget();}
                        continue;
                    }
                    if(focused){
                        ++counts[id].tried;
                        if(shiftBranch(w,n,6*(id%9),true))++counts[id].changed;
                        else if(!w.rnd(5)){
                            exposed.clear();visit(w,n,true,counts[id],exposed);
                        }
                        continue;
                    }
                    if(targeted){
                        ++counts[id].tried;
                        if(wishes.donate(w,n,2*(id%6))){++counts[id].changed;w.forget();}
                    }
                    if(config.VACANCYWALK>=2){
                        ++counts[id].tried;
                        int slack=persistent?(4+8*(id%6)):(id%4)*6;
                        bool useCached=cached && w.rnd(persistent?3:5);
                        bool fit=useCached?pooled.cachedExchange(w,n,slack):
                            (pool?pooled:menu).exchange(w,n,slack);
                        if(fit){
                            ++counts[id].changed;w.forget();
                        }
                    }
                    if(branches && w.rnd(3)){
                        ++counts[id].tried;
                        if(shiftBranch(w,n,4*(id%9)))++counts[id].changed;
                    }
                    if(claims && !w.rnd(2)){
                        ++counts[id].tried;
                        bool ok=config.VACANCYWALK==10?pooled.assistCompatible(w,n,2*(id%8)):
                            pooled.assist(w,n,2*(id%8));
                        if(ok){++counts[id].changed;w.forget();}
                        continue;
                    }
                    exposed.clear();
                    if(targeted && w.rnd(4))continue;
                    visit(w,n,true,counts[id],exposed);
                    if(!exposed.empty()){
                        for(int k=0;k<2;++k){
                            int m=exposed[w.rnd(exposed.size())];
                            ++counts[id].follow;
                            visit(w,m,false,counts[id],exposed);
                        }
                    }
                }
                mergeWalk(local,w.a.trees);
            }
            if(persistent)previous=w.a.trees;
            children[id]=move(local);
            #pragma omp barrier
            for(int stride=1;stride<teamCount;stride*=2){
                if(id%(2*stride)==0 && id+stride<teamCount)
                    mergeWalk(children[id],children[id+stride]);
                #pragma omp barrier
            }
            #pragma omp single
            {
                best=children[0];
                fprintf(stderr,"walk epoch=%d score=%d\n",e+1,treeTotal(best));
            }
        }
        counts[id].work=workClock.units;
        maskSearch=nullptr;
        walkBounds=nullptr;
        walkCorridors=nullptr;
        useMeetPath=false;
        walkGuide=nullptr;
        useVacancyRepair=false;
    }
    if(distribute && getenv("MOVESTATS")){
        JobTimes sums[2];
        for(const auto& pair:jobTimes)for(int k=0;k<2;++k){sums[k].compute+=pair[k].compute;sums[k].span+=pair[k].span;}
        fprintf(stderr,"MENU worker_seconds=%.3f/%.3f wait_and_dispatch=%.3f/%.3f\n",
            sums[0].compute,sums[1].compute,sums[0].span-sums[0].compute,sums[1].span-sums[1].compute);
    }
    restoreTrees(board,best);
    long long tried=0,changed=0,follow=0;uint64_t work=0;
    for(auto& c:counts){tried+=c.tried;changed+=c.changed;follow+=c.follow;work+=c.work;}
    fprintf(stderr,"walk initial=%d final=%d tried=%lld changed=%lld follow=%lld work=%llu\n",
            initial,board.score,tried,changed,follow,(unsigned long long)work);
}
}
