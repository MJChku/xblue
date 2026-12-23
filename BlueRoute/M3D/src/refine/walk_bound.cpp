// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/refine/walk_bound.hpp"
#include "routing/refine/vacancy_menu.hpp"

namespace routing {
void PortalBound::build(const Layout& base,int n,int target,int cap,const VacancyMenu* released){
    limit=-1;portals.clear();
    if(cap<0 || cap>=65534)return;
    limit=cap;
    const int root=nets[n].root;
    // Values missing from this truncated reverse search cannot participate
    // in a path with a legal root prefix and total length <= cap.
    distance.assign(V,UINT16_MAX);
    vector<vector<int>> buckets(cap+1);
    buckets[0].push_back(target);distance[target]=0;
    vector<int> boundary;
    for(int d=0;d<=cap;++d)for(int u:buckets[d]){
        if(distance[u]!=d)continue;
        for(int i=0;i<6;++i){
            auto [v,edge]=rotatedSteps[u][i];
            if(v<0 || (pin[v]>=0 && pin[v]!=n))continue;
            int next=d+edge;
            if(next>=distance[v] || next+lower(root,v)>cap)continue;
            bool blocked=base.owner[v]>=0 && base.owner[v]!=n &&
                         (!released || released->releaseCost[v]==INT_MAX);
            if(blocked){
                if(distance[v]==UINT16_MAX)boundary.push_back(v);
            }else buckets[next].push_back(v);
            distance[v]=next;
        }
    }
    portals.reserve(boundary.size());
    for(int v:boundary){
        int tail=distance[v];portals.push_back({v,tail,lower(root,v)+tail});
        distance[v]=UINT16_MAX;
    }
    sort(portals.begin(),portals.end(),[](auto a,auto b){return a.key<b.key;});
}
WalkBounds::WalkBounds(const Layout& board,int threads){
    size_t sinks=0;for(const auto& net:nets)sinks+=net.sink.size();
    if(atlas.origin.empty() || sinks*size_t(V)>80000000)return;
    physical.resize(V);request.resize(V);
    if(config.WALKFAST==7 || (config.WALKFAST==13 || config.WALKFAST==14)){
        int unit=*min_element(ld.begin(),ld.end());
        planes.resize(V);
        for(int v=0;v<V;++v)for(int k=0;k<8;++k)
            planes[v][k]=((k&1)?1:-1)*unit*px[v]+((k&2)?1:-1)*unit*py[v]+((k&4)?1:-1)*via*pz[v];
    }
    #pragma omp parallel for num_threads(threads) schedule(dynamic)
    for(int n=0;n<N;++n)updatePhysical(board,n);
}
void WalkBounds::updatePhysical(const Layout& board,int n){
    int unit=min(via,*min_element(ld.begin(),ld.end()));
    for(int t:nets[n].sink)physical[t].build(board,n,t,board.depth[t]+max(32*unit,board.depth[t]/3),nullptr);
}
void WalkBounds::updateRequests(const Layout& board,int n,const VacancyMenu& menu){
    for(int t:nets[n].sink)request[t].build(board,n,t,board.depth[t]-1,&menu);
}
QueryBound::QueryBound(const Worker& w,int n,int target,int cap,const VacancyMenu* menu,bool enabled){
    if(!walkBounds || !enabled)return;
    const auto& table=(menu?walkBounds->request:walkBounds->physical)[target];
    if(table.limit<cap || table.limit<0)return;
    suffix=table.distance.data();fromRoot=atlas.origin[nets[n].root];
    if((menu && requestOnReference) || (!menu && sampleOnReference))return;
    intercept.fill(INT_MAX);
    int extras=0;
    for(auto portal:table.portals){
        if(portal.key>cap)break;
        int v=portal.v,m=w.a.owner[v];
        if(menu){
            if(m>=0 && m!=n && (m!=menu->owner[v] || menu->releaseCost[v]==INT_MAX))continue;
        }else if(m>=0 && w.groupIndex[m]<0)continue;
        if(count==int(origin.size())){
            floor=min(floor,portal.key);
            if(walkBounds->planes.empty())break;
            if(extras++==32){residual=portal.key;break;}
            usePlanes=true;
            const auto& plane=walkBounds->planes[v];
            #pragma omp simd
            for(int k=0;k<8;++k)intercept[k]=min(intercept[k],portal.tail-plane[k]);
            continue;
        }
        origin[count]=atlas.origin[v];tail[count++]=portal.tail;
    }
}
}
