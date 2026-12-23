// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/search/repair_wave.hpp"

namespace routing {

void RepairGrid::init() {
    if ((!config.REPAIRWAVE && !config.ATTACHWAVE && !config.EXTENDWAVE && !config.BOUNDEDWAVE) || !waveGrid.index.empty()) return;
    // Reuse the session's translated distance atlas, whose size is
    // independent of pin count. Its fallback remains available on larger grids.
    if(atlas.origin.empty())return;
    size_t cells=(size_t(W)+2)*(size_t(H)+2)*(size_t(L)+2);
    if(cells>2000000)return;
    stride=W+2; plane=stride*(H+2); size=int(cells);
    const int delta[]={-1,1,-stride,stride,-plane,plane};
    const int row=2*W-1, slab=row*(2*H-1);
    const int boundDelta[]={-1,1,-row,row,-slab,slab};
    for (int k=0;k<12;++k) {dir[k]=delta[k%6];boundDirection[k]=boundDelta[k%6];}
    step.resize(L);
    for(int z=0;z<L;++z)for(int j=0;j<12;++j)step[z][j]=j%6<4?ld[z]:via;
    planar.resize(size);
    index.resize(V); original.assign(size,-1); layer.resize(size); boundIndex.resize(size);
    for (int v=0;v<V;++v) {
        int cell=(pz[v]+1)*plane+(py[v]+1)*stride+px[v]+1;
        index[v]=cell; original[cell]=v; layer[cell]=pz[v];planar[cell]=ld[pz[v]]; boundIndex[cell]=atlas.offset[v];
    }
    vector<int> targets;
    for(int v=0;v<V;++v)if(terminal[v]>=0)targets.push_back(v);
    if(targets.size()*size_t(size)>90000000 || *max_element(ld.begin(),ld.end())>65535)return;
    for(auto &slab:bound)for(auto &row:slab)if(*max_element(row.begin(),row.end())>65535)return;
    lowerTo.resize(V);
    #pragma omp parallel for num_threads(min(16,max(1,config.THREADS)))
    for(size_t i=0;i<targets.size();++i){
        int target=targets[i];auto& row=lowerTo[target];row.resize(size);
        for(int v=0;v<V;++v)row[index[v]]=lower(v,target);
    }
}

void RepairWave::prepare(const RepairGrid& grid, const Layout& board, int net,
                         const vector<int>& group, const vector<int>& ban, int stamp, int toll) {
    this->board=&board;this->group=&group;this->ban=&ban;
    this->net=net;this->stamp=stamp;fee=toll;wideReady=false;
    if(parent.empty()){parent.resize(grid.size);maxStep=max(via,*max_element(ld.begin(),ld.end()));}
    small=!grid.lowerTo.empty() && N<=INT16_MAX && toll>=0 && toll<INT16_MAX-8;
    if(small)compact.prepare(grid,board,net,group,ban,stamp,toll);
    else prepareWide(grid);
}

void RepairWave::prepareWide(const RepairGrid& grid){
    const auto& board=*this->board;const auto& group=*this->group;const auto& ban=*this->ban;
    if(available.empty()){
        available.assign(grid.size,-1);owner.resize(grid.size);entry.resize(grid.size);
    }
    wideReady=true;
    chargeTable.resize(group.size()+1);
    for(size_t i=0;i<group.size();++i)chargeTable[i+1]=group[i]<0;
    for(int start=0;start<V;start+=W){
        int cell=grid.index[start];
        #pragma omp simd
        for(int x=0;x<W;++x){
            int v=start+x,m=board.owner[v];
            bool charged=chargeTable[max(-1,m)+1];
            available[cell+x]=(ban[v]==stamp || (pin[v]>=0 && pin[v]!=net))?-1:INT_MAX;
            owner[cell+x]=charged?m:-1;
            entry[cell+x]=charged?fee+min(8,board.load[v]):0;
        }
    }
}

bool RepairWave::path(const RepairGrid& grid, const Edges& sources, const vector<int>& depth,
                      int target, int cap, int rotation, int toll) {
    if(small && !grid.lowerTo[target].empty() && int64_t(cap)+maxStep+toll+9<INT16_MAX &&
       all_of(sources.begin(),sources.end(),[&](auto edge){return unsigned(depth[edge.first])<INT16_MAX;}))
        return compact.path<false>(grid,sources,depth,target,cap,rotation,toll,0,parent);
    if(!wideReady)prepareWide(grid);
    const int goal=grid.index[target];
    const int* bound=atlas.origin[target];
    distance=available;
    buckets.reset(cap);
    auto enqueue=[&](int cell,int from,int key) {
        parent[cell]=from;buckets.push(cell,key);
    };
    // Sources can expand but may never be re-entered. The sentinel also
    // distinguishes an unexpanded source from a closed or blocked cell.
    constexpr int source=-2;
    for (auto [v,p]:sources) {
        int cell=grid.index[v], g=depth[v];
        int key=g+bound[grid.boundIndex[cell]];
        enqueue(cell,-1,key); distance[cell]=source;
    }
    const int* directions=grid.dir+rotation;
    uint64_t pops=0;
    for(int u;(u=buckets.pop())>=0;){
            int low=buckets.low,g=distance[u];
            if (g==-1) continue;
            ++pops;
            // Search::pop charges once for each returned cell. It discards
            // stale tickets inside that call; a terminal wins before the cap.
            if (u==goal || low>cap) {
                workClock.units+=pops;
                return u==goal;
            }
            const int* localBound=bound+grid.boundIndex[u];
            if (g==source) g=low-*localBound;
            distance[u]=-1;
            const int* step=grid.step[grid.layer[u]].data()+rotation;
            int m=owner[u];
            for (int j=0;j<6;++j) {
                int v=u+directions[j], d=g+step[j];
                if (d>=distance[v]) continue;
                int fee=entry[v];
                if (m>=0 && m==owner[v]) fee-=toll-1;
                d+=fee;
                if (d<distance[v]) {
                    distance[v]=d; enqueue(v,u,d+localBound[grid.boundDirection[j+rotation]]);
                }
            }
    }
    workClock.units+=pops+1; // the last empty pop
    return false;
}

} // namespace routing
