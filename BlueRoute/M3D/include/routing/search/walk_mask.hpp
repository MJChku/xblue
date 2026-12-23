// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/parallel/worker.hpp"
#include "routing/search/walk_tiles.hpp"
#include "routing/search/walk_oracle.hpp"

namespace routing {
struct VacancyMenu;
struct MaskGeometry {
    vector<vector<uint16_t>> heuristic;
    vector<array<int,12>> steps;
    explicit MaskGeometry(int threads);
};
struct OpenNeighbors {
    vector<unsigned char> open,neighbors;
    vector<Ptr> snapshot;
    int generation=-1;
    uint64_t revision=UINT64_MAX;
    int receiver=-1;
    vector<int> group;
    void syncGrants(Worker& w,int n,const VacancyMenu* menu);
    void sync(Worker& w,const VacancyMenu* menu);
    void set(int cell,bool value);
};
struct MaskSearch {
    const MaskGeometry& grid;
    OpenNeighbors physical,request;
    SuffixOracle oracle;
    unique_ptr<TileWave> tileWave;
    OpenNeighbors* active=nullptr;
    Worker* context=nullptr;
    const VacancyMenu* menuContext=nullptr;
    int netContext=-1;
    bool ready=false;
    vector<int> deferredBans;
    void ensure();
    vector<int> undo,head,parent;
    vector<uint32_t> label;
    vector<PackedWave::Ticket> tickets;
    uint32_t cursor=UINT32_MAX;
    explicit MaskSearch(const MaskGeometry& g):grid(g){}
    void set(int v,bool value);
    void begin(Worker& w,int n,const VacancyMenu* menu,const vector<int>& bans,const Worker::GroupRoutes& obstacles);
    void end();
    template<bool Request>
    bool path(Worker& w,int n,const Edges& sources,int target,int cap,int rotation,
              const VacancyMenu* menu,int divisor,vector<int>* path);
};
inline thread_local MaskSearch* maskSearch=nullptr;
struct MaskScope {
    MaskScope(Worker& w,int n,const VacancyMenu* menu,const vector<int>& bans,const Worker::GroupRoutes& obstacles){
        if(maskSearch)maskSearch->begin(w,n,menu,bans,obstacles);
    }
    ~MaskScope(){if(maskSearch)maskSearch->end();}
};
}
