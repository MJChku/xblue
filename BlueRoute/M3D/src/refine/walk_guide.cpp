// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/refine/walk_guide.hpp"
#include "routing/search/repair_wave.hpp"

namespace routing {
WalkGuide::WalkGuide(const Layout& base,int threads) {
    const auto& grid=repairGrid;
    size_t sinks=0;
    for(const auto& net:nets)sinks+=net.sink.size();
    if(grid.index.empty() || sinks*size_t(grid.size)>128000000)return;
    const int unit=min(via,*min_element(ld.begin(),ld.end()));
    if(unit<=0)return;
    distance.resize(V);
    #pragma omp parallel num_threads(threads)
    {
        vector<vector<int>> buckets;
        vector<int> dist(V);
        #pragma omp for schedule(dynamic)
        for(int n=0;n<N;++n)for(int target:nets[n].sink){
            // Limit preprocessing to cells which a near-incumbent route could
            // visit. For all other cells the original geometric bound applies.
            const int root=nets[n].root;
            int radius=base.depth[target]+max(16*unit,base.depth[target]/4);
            if(radius>=65535)continue;
            buckets.resize(radius+1);
            fill(dist.begin(),dist.end(),INT_MAX);
            buckets[0].push_back(target);dist[target]=0;
            auto& row=distance[target];row.resize(grid.size);
            for(int v=0;v<V;++v){
                int h=lower(v,target);
                // Clip the empirical detour, including for unreachable cells.
                row[grid.index[v]]=min(65535,h+min(12*unit,max(0,radius-lower(root,v)-h)));
            }
            for(int d=0;d<=radius;++d){
                for(int u:buckets[d]){
                    if(dist[u]!=d)continue;
                    int cell=grid.index[u],h=lower(u,target);
                    row[cell]=min<int>(row[cell],max(h,d-unit));
                    for(int v:adj[u]){
                        if(v<0 || (base.owner[v]>=0 && base.owner[v]!=n))continue;
                        int next=d+delay(u,v);
                        if(next<dist[v] && next+lower(root,v)<=radius){
                            dist[v]=next;buckets[next].push_back(v);
                        }
                    }
                }
                buckets[d].clear();
            }
        }
    }
}
}
