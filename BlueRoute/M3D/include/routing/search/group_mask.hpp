// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include <cstring>
#include "routing/core/layout.hpp"

namespace routing {
// Owner arrays may include temporary edits outside Layout::put/remove.
// Compare every word of the live array before reusing its net bitplanes.
struct GroupMask {
    vector<int> snapshot;
    vector<uint64_t> occupied,byNet,forbidden,pins;
    vector<vector<int>> netPins;
    template<class Routes>
    void prepare(const Layout& board,int n,const vector<int>& group,const vector<int>& bans,const Routes& obstacles){
        int words=(V+63)/64;
        if(snapshot.empty()){
            snapshot.assign(V,-1);occupied.resize(words);byNet.resize(size_t(N)*words);
            pins.resize(words);netPins.resize(N);
            for(int v=0;v<V;++v)if(pin[v]>=0){
                pins[v/64]|=uint64_t(1)<<(v%64);netPins[pin[v]].push_back(v);
            }
        }
        for(int w=0;w<words;++w){
            int start=w*64,count=min(64,V-start);
            auto* old=snapshot.data()+start;auto* now=board.owner.data()+start;
            if(memcmp(old,now,count*sizeof(int))==0)continue;
            uint64_t bits=occupied[w];
            for(int j=0;j<count;++j)if(old[j]!=now[j]){
                uint64_t bit=uint64_t(1)<<j;
                if(old[j]>=0)byNet[size_t(old[j])*words+w]&=~bit;
                if(now[j]>=0){byNet[size_t(now[j])*words+w]|=bit;bits|=bit;}
                else bits&=~bit;
                old[j]=now[j];
            }
            occupied[w]=bits;
        }
        forbidden=occupied;
        for(int m=0;m<N;++m)if(group[m]>=0){
            const uint64_t* grant=byNet.data()+size_t(m)*words;
            for(int w=0;w<words;++w)forbidden[w]&=~grant[w];
        }
        // A pin of n is still subject to the occupancy and explicit bans.
        for(int v:netPins[n])pins[v/64]&=~(uint64_t(1)<<(v%64));
        for(int w=0;w<words;++w)forbidden[w]|=pins[w];
        for(int v:netPins[n])pins[v/64]|=uint64_t(1)<<(v%64);
        auto ban=[&](int v){forbidden[v/64]|=uint64_t(1)<<(v%64);};
        for(int v:bans)ban(v);
        for(auto &tree:obstacles)if(tree)for(auto [v,p]:tree->edges)ban(v);
    }
    uint32_t window(int first)const{
        unsigned shift=unsigned(first)%64;
        size_t w=unsigned(first)/64;
        uint64_t bits=forbidden[w]>>shift;
        if(shift>32 && w+1<forbidden.size())bits|=forbidden[w+1]<<(64-shift);
        return uint32_t(bits);
    }
    void distances(int v,int count,int* out)const{
        // Unsigned shifts give the same lane order on scalar and SIMD builds.
        for(int j=0;j<count;j+=32){
            uint32_t bits=window(v+j);
            for(int k=0;k<min(32,count-j);++k)out[j+k]=(bits&(uint32_t(1)<<k))?-1:0x3fffffff;
        }
    }
};
}
