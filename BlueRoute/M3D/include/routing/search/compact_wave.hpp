// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#ifdef __AVX2__
#include <immintrin.h>
#include <cstring>
#endif
#include "routing/schedule/clock.hpp"
#include "routing/core/layout.hpp"
#include "routing/search/lifo_buckets.hpp"

namespace routing {
// For small labels all the mutable cost data for a neighbor fits in one word.
// The high physical bit records its contribution to the viability count.
struct CompactWave {
    struct Cell {int16_t distance,owner,entry; uint16_t physical;};
    static constexpr int fresh=INT16_MAX,source=INT16_MIN;
    vector<Cell> initial,cells;
    vector<vector<int>> stacks;
    int lastLow=1,lastHigh=0;

    template<class Grid>
    void prepare(const Grid& grid,const Layout &board,int net,const vector<int>& groups,
                 const vector<int>& ban,int stamp,int toll){
        if(initial.empty())initial.assign(grid.size,{-1,-1,0,0});
        for(int v=0;v<V;v+=W){
            Cell *out=initial.data()+grid.index[v];
            for(int x=0;x<W;++x){
                int i=v+x,m=board.owner[i];
                bool foreign=m>=0 && groups[m]<0;
                out[x]={int16_t(ban[i]!=stamp && (pin[i]<0 || pin[i]==net)?fresh:-1),
                        int16_t(foreign?m:-1),int16_t(foreign?toll+min(8,board.load[i]):0),0};
            }
        }
    }

#ifdef __AVX2__
    static int64_t packed(const Cell& c){
        int64_t word;memcpy(&word,&c,sizeof(word));return word;
    }
    // Four horizontal lanes, then two vertical lanes. A lane is one entire
    // Cell. Only its low 16-bit comparison decides whether it can relax.
    static int relaxMask(const Cell* c,int stride,int plane,int planarCost,int viaCost,int own,int discount){
        auto four=_mm256_set_epi64x(packed(c[stride]),packed(c[-stride]),packed(c[1]),packed(c[-1]));
        auto two=_mm_set_epi64x(packed(c[plane]),packed(c[-plane]));
        const auto owner=_mm256_set1_epi16(own);
        const auto rebate=_mm256_set1_epi16(own<0?0:discount);
        auto cost=_mm256_add_epi16(_mm256_set1_epi16(planarCost),_mm256_srli_epi64(four,32));
        auto same=_mm256_cmpeq_epi16(owner,_mm256_srli_epi64(four,16));
        cost=_mm256_sub_epi16(cost,_mm256_and_si256(same,rebate));
        auto vcost=_mm_add_epi16(_mm_set1_epi16(viaCost),_mm_srli_epi64(two,32));
        auto vsame=_mm_cmpeq_epi16(_mm256_castsi256_si128(owner),_mm_srli_epi64(two,16));
        vcost=_mm_sub_epi16(vcost,_mm_and_si128(vsame,_mm256_castsi256_si128(rebate)));
        auto a=_mm256_slli_epi64(_mm256_cmpgt_epi16(four,cost),48);
        auto b=_mm_slli_epi64(_mm_cmpgt_epi16(two,vcost),48);
        return _mm256_movemask_pd(_mm256_castsi256_pd(a)) |
                (_mm_movemask_pd(_mm_castsi128_pd(b))<<4);
    }
#endif
    template<bool PhysicalLimit=true,class Grid>
    bool path(const Grid &g,const Edges& sources,const vector<int>& depth,int target,
              int cap,int rot,int toll,int limit,vector<int>& parent){
        cells=initial;
        for(int k=lastLow;k<=lastHigh;++k)stacks[k].clear();
        int low=INT_MAX;
        int high=cap+2*max(via,*max_element(ld.begin(),ld.end()))+toll+9;
        for(auto [v,p]:sources)high=max(high,depth[v]+int(g.lowerTo[target][g.index[v]]));
        if(int(stacks.size())<=high)stacks.resize(high+1);
        lastHigh=high;
        auto* cell=cells.data();
        const auto* h=g.lowerTo[target].data();
        int viable=0,goal=g.index[target];
        for(auto [v,p]:sources){
            int c=g.index[v],d=depth[v];
            bool live=PhysicalLimit && d+h[c]<=limit;
            viable+=live;
            cell[c].distance=source;
            cell[c].physical=uint16_t(d | (int(live)<<15));
            low=min(low,d+h[c]);stacks[d+h[c]].push_back(c);parent[c]=-1;
        }
        const auto* dir=g.dir+rot;
        uint64_t pops=0;
        while(low<=high){
            if(stacks[low].empty()){++low;continue;}
            int u=stacks[low].back();stacks[low].pop_back();
            if constexpr(PhysicalLimit)++pops;
            Cell center=cell[u];int d=center.distance;
            if(d==source)d=low-h[u];
            else if(d<0)continue;
            if constexpr(!PhysicalLimit)++pops;
            if(u==goal || low>cap || (PhysicalLimit && !viable)){
                lastLow=low;workClock.units+=pops;return u==goal;
            }
            viable-=center.physical>>15;
            int real=center.physical&32767;
            cell[u].distance=-1;
            const int* step=g.step[g.layer[u]].data()+rot;
#ifdef __AVX2__
            unsigned mask=relaxMask(cell+u,g.stride,g.plane,d+g.planar[u],d+via,center.owner,toll-1);
            mask=((mask|(mask<<6))>>rot)&63;
            while(mask){
                int j=__builtin_ctz(mask);mask&=mask-1;
#else
            for(int j=0;j<6;++j){
#endif
                int v=u+dir[j],s=step[j];Cell old=cell[v];
                int cost=d+s+old.entry;
                if(center.owner>=0 && center.owner==old.owner)cost-=toll-1;
#ifndef __AVX2__
                if(cost>=old.distance)continue;
#endif
                int physical=real+s;bool live=PhysicalLimit && physical+h[v]<=limit;
                viable+=int(live)-int(old.physical>>15);
                cell[v].distance=int16_t(cost);if constexpr(PhysicalLimit)cell[v].physical=uint16_t(physical | (int(live)<<15));
                parent[v]=u;stacks[cost+h[v]].push_back(v);
            }
        }
        lastLow=low;workClock.units+=pops+(!PhysicalLimit);return false;
    }
};
}
