// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include <cstring>
#include "routing/core/geometry.hpp"

namespace routing {
struct WaveCertificate {
    struct Span {int first,count;};
    Edges seeds; // (vertex, initial distance), in insertion order
    vector<Span> spans;
    vector<uint64_t> snapshot;
    vector<int> path;
    uint64_t pops=0;
    int cap=-1;
};

// A source comes with the length of a physical path from root. Each
// horizontal step costs at least minPlanar, and each layer change costs via.
// Thus every site admitted at priority <= cap is in the rectangle between
// root and target, dilated by the remaining horizontal detour allowance.
struct ChainCertificates {
    vector<int> targetSlot;
    vector<array<WaveCertificate,6>> records;
    vector<uint64_t> occupied,banned,current;
    vector<int> touched;
    int activeStamp=0,minPlanar=0;

    void init(size_t n,int vertices){
        size_t words=(n+63)/64;
        occupied.assign(words,UINT64_MAX);current=occupied;banned.resize(words);
        targetSlot.assign(vertices,-1);minPlanar=*min_element(ld.begin(),ld.end());
    }
    void set(int c,bool closed){
        int w=c/64;uint64_t mask=uint64_t(1)<<(c%64);
        occupied[w]=closed?occupied[w]|mask:occupied[w]&~mask;
        current[w]=occupied[w]|banned[w];
    }
    void begin(int stamp){
        if(activeStamp==stamp)return;
        for(int w:touched){banned[w]=0;current[w]=occupied[w];}
        touched.clear();activeStamp=stamp;
    }
    void reserve(int c,int stamp){
        begin(stamp);int w=c/64;
        if(!banned[w])touched.push_back(w);
        uint64_t bit=uint64_t(1)<<(c%64);
        banned[w]|=bit;current[w]|=bit;
    }
    WaveCertificate& record(int target,int rot){
        int &i=targetSlot[target];
        if(i<0){i=int(records.size());records.emplace_back();}
        return records[i][rot];
    }
    bool valid(const WaveCertificate& r,const Edges& seeds,const vector<int>& depth,int cap)const{
        if(!r.pops || (r.path.empty()?cap!=r.cap:cap<r.cap) || seeds.size()!=r.seeds.size())return false;
        for(size_t i=0;i<seeds.size();++i){
            int v=seeds[i].first;
            if(r.seeds[i].first!=v || r.seeds[i].second!=depth[v])return false;
        }
        size_t offset=0;
        for(auto span:r.spans){
            if(memcmp(current.data()+span.first,r.snapshot.data()+offset,span.count*sizeof(uint64_t)))return false;
            offset+=span.count;
        }
        return true;
    }
    void domain(WaveCertificate& r,int root,int t,int cap,const vector<int>& index){
        r.spans.clear();
        int x0=min(px[root],px[t]),x1=max(px[root],px[t]);
        int y0=min(py[root],py[t]),y1=max(py[root],py[t]);
        int low=minPlanar;
        for(int z=0;z<L;++z){
            int64_t spare=int64_t(cap)-int64_t(via)*(abs(z-pz[root])+abs(z-pz[t]))
                                     -int64_t(low)*(x1-x0+y1-y0);
            if(spare<0)continue;
            int extra=low>0?int(min<int64_t>(W+H,spare/(2LL*low))):W+H;
            for(int y=max(0,y0-extra);y<=min(H-1,y1+extra);++y){
                int room=extra-max({0,y0-y,y-y1});
                int row=(z*H+y)*W;
                int first=index[row+max(0,x0-room)]/64;
                int end=1+index[row+min(W-1,x1+room)]/64;
                if(!r.spans.empty() && first<=r.spans.back().first+r.spans.back().count)
                    r.spans.back().count=end-r.spans.back().first;
                else r.spans.push_back({first,end-first});
            }
        }
        size_t words=0;for(auto span:r.spans)words+=span.count;
        r.snapshot.resize(words);
    }
    void save(WaveCertificate& r,const Edges& seeds,const vector<int>& depth,int cap,
              int root,int t,int goal,uint64_t pops,const vector<int>& parent,const vector<int>& index){
        if(r.cap!=cap)domain(r,root,t,cap,index);
        r.cap=cap;r.pops=pops;r.seeds.clear();
        for(auto [v,p]:seeds)r.seeds.emplace_back(v,depth[v]);
        r.path.clear();for(int u=goal;u>=0;u=parent[u])r.path.push_back(u);
        size_t offset=0;
        for(auto span:r.spans){
            copy_n(current.data()+span.first,span.count,r.snapshot.data()+offset);offset+=span.count;
        }
    }
};
}
