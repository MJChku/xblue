// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/search/wave_certificate.hpp"
#include "routing/parallel/worker.hpp"

namespace routing {
// Frozen for one finish. All sink bounds and movement costs have the same
// integer values as lower()/delay(). Leave large or high-cost grids on Search.
struct ChainGeometry {
    const vector<int>& index;
    const vector<int>& original;
    const vector<int>& layer;
    const int* directions;
    vector<vector<unsigned short>> rows;
    const vector<vector<unsigned short>>* bounds = nullptr;
    vector<array<int,12>> steps;
    explicit ChainGeometry(int threads)
        : index(waveGrid.index.empty()?repairGrid.index:waveGrid.index),
          original(waveGrid.index.empty()?repairGrid.original:waveGrid.original),
          layer(waveGrid.index.empty()?repairGrid.layer:waveGrid.layer),
          directions(waveGrid.index.empty()?repairGrid.dir:waveGrid.dir) {
        if(index.empty())return;
        steps.resize(L);
        for(int z=0;z<L;++z)for(int i=0;i<12;++i)steps[z][i]=i%6<4?ld[z]:via;
        if(!waveGrid.index.empty()){bounds=&waveGrid.lowerTo;return;}
        if(!repairGrid.lowerTo.empty()){bounds=&repairGrid.lowerTo;return;}
        size_t count=0;
        for(const auto& n:nets)count+=n.sink.size();
        if(count*original.size()>90000000)return;
        for(const auto& slab:bound)for(const auto& row:slab)
            if(*max_element(row.begin(),row.end())>65535)return;
        rows.resize(V);
        // Build distinct terminal rows even if an input lists a sink twice.
        vector<int> targets;
        for(int t=0;t<V;++t)if(terminal[t]>=0)targets.push_back(t);
        #pragma omp parallel for num_threads(threads)
        for(size_t i=0;i<targets.size();++i){
            int t=targets[i];auto& h=rows[t];h.resize(original.size());
            for(int v=0;v<V;++v)h[index[v]]=lower(v,t);
        }
        bounds=&rows;
    }
};

struct ChainWave {
    const ChainGeometry& grid;
    vector<int> occupied,ban,parent,head;
    vector<uint32_t> label;
    vector<PackedWave::Ticket> tickets;
    ChainCertificates certificates;
    uint32_t cursor=0;
    void setOwner(int c,int m){occupied[c]=m;certificates.set(c,m!=-1);}
    explicit ChainWave(const ChainGeometry& g):grid(g){
        if(!g.bounds)return;
        size_t size=g.original.size();
        occupied.assign(size,-2);ban.resize(size);parent.resize(size);label.resize(size);
        tickets.reserve(V);certificates.init(size,V);
    }
    void snapshot(const Layout& board){
        if(!grid.bounds)return;
        for(int v=0;v<V;++v)setOwner(grid.index[v],pin[v]<0?board.owner[v]:-2);
    }
    void release(const Layout& board,int net,bool open){
        if(!grid.bounds)return;
        for(auto [v,p]:board.trees[net]->edges)
            if(pin[v]<0)setOwner(grid.index[v],open?-1:net);
    }
    void pins(int n,bool open){
        if(!grid.bounds)return;
        int owner=open?-1:-2;
        setOwner(grid.index[nets[n].root],owner);
        for(int t:nets[n].sink)setOwner(grid.index[t],owner);
    }
    void reserve(int v,int stamp){if(grid.bounds){int c=grid.index[v];ban[c]=stamp;certificates.reserve(c,stamp);}}
    int previous(int v)const{
        int p=parent[grid.index[v]];
        return p<0?-1:grid.original[p];
    }
    template<bool Charged>
    bool path(const Edges& sources,const vector<int>& depth,int root,int target,int cap,int rot,int stamp,int toll){
        // cap+2 leaves one distinct closed marker below every open cost.
        // The caller limits the cap. Testing key <= cap before encoding a
        // candidate keeps every label within this unsigned generation.
        const auto* h=(*grid.bounds)[target].data();
        WaveCertificate* record=nullptr;
        if constexpr(!Charged){
            certificates.begin(stamp);record=&certificates.record(target,rot);
            if(certificates.valid(*record,sources,depth,cap)){
                int p=-1;
                for(auto i=record->path.rbegin();i!=record->path.rend();++i){parent[*i]=p;p=*i;}
                workClock.units+=record->pops;
                return !record->path.empty();
            }
        }
        int maxKey=Charged?max(cap,int(h[grid.index[root]])):cap;
        uint32_t span=uint32_t(maxKey)+2;
        if(cursor<span){fill(label.begin(),label.end(),UINT32_MAX);cursor=UINT32_MAX;}
        uint32_t base=cursor-span;cursor=base;
        if(int(head.size())<=maxKey)head.resize(maxKey+1);
        fill_n(head.begin(),maxKey+1,-1);tickets.clear();
        int lo=maxKey+1,hi=-1;
        auto push=[&](int v,int p,int cost,int key){
            label[v]=base+1+cost;parent[v]=p;
            int id=tickets.size();tickets.push_back({v,head[key]});head[key]=id;
            lo=min(lo,key);hi=max(hi,key);
        };
        if constexpr(Charged){
            int c=grid.index[root];push(c,-1,0,h[c]);
        }else for(auto [v,p]:sources){
            int c=grid.index[v],d=depth[v],key=d+h[c];
            if(key<=cap && base+1+d<label[c])push(c,-1,d,key);
        }
        int goal=grid.index[target];
        uint64_t pops=0;
        while(lo<=hi){
            int id=head[lo];if(id<0){++lo;continue;}
            auto item=tickets[id];head[lo]=item.next;
            int u=item.v;
            if(label[u]==base)continue;
            int cost=label[u]-base-1;label[u]=base;++pops;
            if(u==goal){
                if constexpr(!Charged)certificates.save(*record,sources,depth,lo,root,target,goal,pops,parent,grid.index);
                workClock.units+=pops;return true;
            }
            const auto* steps=grid.steps[grid.layer[u]].data()+rot;
            int own=occupied[u];
            for(int j=0;j<6;++j){
                int v=u+grid.directions[rot+j],m=occupied[v];
                if((Charged?m==-2:m!=-1) || ban[v]==stamp)continue;
                int d=cost+steps[j];
                if constexpr(Charged){if(m>=0)d+=m==own?toll/5:toll;}
                int key=d+h[v];
                if(key<=cap && base+1+d<label[v])push(v,u,d,key);
            }
        }
        if constexpr(!Charged)certificates.save(*record,sources,depth,cap,root,target,-1,pops+1,parent,grid.index);
        workClock.units+=pops+1;return false;
    }
};
} // namespace routing
