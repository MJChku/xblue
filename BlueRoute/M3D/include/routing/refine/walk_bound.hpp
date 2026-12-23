// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/parallel/worker.hpp"

namespace routing {
struct VacancyMenu;
struct PortalBound {
    struct Portal {int v,tail,key;};
    int limit=-1;
    vector<uint16_t> distance;
    vector<Portal> portals;
    void build(const Layout& base,int n,int target,int cap,const VacancyMenu* released);
};
struct WalkBounds {
    vector<PortalBound> physical,request;
    using Projection=array<int,8>;
    vector<Projection> planes;
    void updatePhysical(const Layout& board,int n);
    explicit WalkBounds(const Layout& board,int threads);
    void updateRequests(const Layout& board,int n,const VacancyMenu& menu);
};
inline thread_local WalkBounds* walkBounds=nullptr;
inline thread_local bool sampleOnReference=false,requestOnReference=false;
struct QueryBound {
    const uint16_t* suffix=nullptr;
    const int* fromRoot=nullptr;
    int floor=INT_MAX,count=0;
    array<const int*,3> origin{};
    array<int,3> tail{};
    WalkBounds::Projection intercept{};
    bool usePlanes=false;
    int residual=INT_MAX;
    int estimate(int v,int geometric)const{
        if(!suffix)return geometric;
        int base=suffix[v];
        if(base<=geometric)return geometric;
        int offset=atlas.offset[v],escape=INT_MAX;
        if(floor!=INT_MAX){
            escape=floor-fromRoot[offset];
            if(usePlanes){
                int support=INT_MIN;
                const auto& plane=walkBounds->planes[v];
                #pragma omp simd reduction(max:support)
                for(int k=0;k<8;++k)support=max(support,plane[k]+intercept[k]);
                if(residual!=INT_MAX)support=min(support,residual-fromRoot[offset]);
                escape=max(escape,support);
            }
        }
        for(int i=0;i<count;++i)escape=min(escape,origin[i][offset]+tail[i]);
        return max(geometric,min(base,escape));
    }
    QueryBound(const Worker& w,int n,int target,int cap,const VacancyMenu* menu,bool enabled=true);
    bool rejects(int v,int g,int cap)const{
        if(!suffix || g+suffix[v]<=cap)return false;
        int offset=atlas.offset[v];
        if(floor!=INT_MAX && g-fromRoot[offset]+floor<=cap)return false;
        for(int i=0;i<count;++i)if(g+origin[i][offset]+tail[i]<=cap)return false;
        return true;
    }
};
}
