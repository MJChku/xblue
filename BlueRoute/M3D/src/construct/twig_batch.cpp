// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/construct/skeleton.hpp"

namespace routing {
namespace {
struct TwigSite {
    int required=-1, occupant=-1, face=-1, extra=0;
    int step[3]={};
};
constexpr int blocked=-2;

// Each helper executes a task without scheduling points in the search. Its
// queue never aliases that of a builder suspended at a taskgroup or barrier.
thread_local unique_ptr<Search> scratch;
}

void SkeletonBuilder::batchTwigs(const vector<int>& order,vector<TwigJob>& jobs) {
    for(int n:order)for(int t:nets[n].sink)if(a.owner[t]!=n)
        jobs.push_back({n,t,++sseq,++rseq,++bseq});
    if(jobs.empty())return;

    vector<TwigSite> sites(V);
    for(int v=0;v<V;++v){
        auto& s=sites[v];int z=pz[v],xy=v-z*WH;
        int face=xy+(z<L/2?0:L-1)*WH;s.face=pin[face];s.occupant=a.owner[v];
        auto require=[&](int owner){
            if(owner>=0)s.required=s.required==-1 || s.required==owner?owner:blocked;
        };
        require(gates[v]);require(pin[v]);
        if(shaft[v]>=0 && pin[v]<0 && s.occupant<0 && (a.owner[face]<0 || pin[face]==shaft[v]))
            require(shaft[v]);
        if(provisional && (*provisional)[v]>=0)s.required=blocked;
        s.extra=(halo[v]>=0?24:0)+(s.face>=0?access:0);
        s.step[0]=layerCost(z,0)+demandPenalty(demand[xy][0],pressure,z)+trackNoise[z*max(W,H)+py[v]][0];
        s.step[1]=layerCost(z,1)+demandPenalty(demand[xy][1],pressure,z)+trackNoise[z*max(W,H)+px[v]][1];
        s.step[2]=via*8+viaExtra;
    }
    auto solveJob=[&](TwigJob& job){
        if(!scratch || scratch->d.size()!=size_t(V))scratch=make_unique<Search>();
        auto& search=*scratch;search.reset();
        int n=job.n,t=job.t;
        int x=px[t],y=py[t],tz=pz[t];
        auto h=[&](int v){return guide[(pz[v]*L+tz)*WH+abs(py[v]-y)*W+abs(px[v]-x)];};
        for(auto [v,p]:a.trees[n]->edges)if(sub[v]!=job.subStamp && removed[v]!=job.removedStamp)
            search.push(v,-1,share*a.depth[v],h(v));
        while(true){
            ++job.pops;
            int u=search.popUnmetered();
            if(u<0 || search.lo>100000000)return;
            if(u==t){
                for(int v=t;v>=0;v=search.par[v])job.path.push_back(v);
                reverse(job.path.begin(),job.path.end());return;
            }
            const auto& from=sites[u];
            for(int k=0;k<6;++k){
                int v=adj[u][k];
                if(v<0 || search.closed[v]==search.epoch || denied[v]==job.banStamp)continue;
                const auto& to=sites[v];
                if(to.required!=-1 && to.required!=n)continue;
                if(to.occupant>=0 && (to.occupant!=n || (v!=t && removed[v]!=job.removedStamp)))continue;
                int cost=search.d[u]+from.step[k/2]+to.extra-(halo[v]==n?24:0)-(to.face==n?access:0);
                if(search.stamp[v]!=search.epoch || cost<search.d[v])search.push(v,u,cost,h(v));
            }
        }
    };
    // The scaffold and costs are frozen across the whole menu variant. Each
    // task writes only its own jobs. Only the builder advances its work meter.
    #pragma omp taskloop grainsize(8) shared(jobs,solveJob)
    for(size_t j=0;j<jobs.size();++j)solveJob(jobs[j]);
    for(const auto& job:jobs)workClock.units+=job.pops;
}
} // namespace routing
