// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/search/walk_tiles.hpp"
#include "routing/search/walk_mask.hpp"
#include "routing/refine/vacancy_menu.hpp"
namespace routing {
TileGeometry::TileGeometry(int threads){
    if(repairGrid.index.empty() || size_t(N)*V>80000000)return;
    int nx=(W+7)/8,ny=(H+7)/8,num=nx*ny;
    unit=*min_element(ld.begin(),ld.end());
    if(unit*(W+H)+via*L>=65535 || unit<=0 || via<=0)return;
    tiles.resize(num*L);index.resize(V);bit.resize(V);simple.resize(N);
    for(int i=0;i<int(tiles.size());++i){
        auto& t=tiles[i];t.x=(i%nx)*8;t.y=(i/nx%ny)*8;t.z=i/num;
        t.next[0]=t.x>0?i-1:-1;t.next[1]=t.x+8<W?i+1:-1;
        t.next[2]=t.y>0?i-nx:-1;t.next[3]=t.y+8<H?i+nx:-1;
        t.next[4]=t.z?i-num:-1;t.next[5]=t.z+1<L?i+num:-1;
        t.vertex.fill(-1);
        for(int y=0;y<8 && y+t.y<H;++y)for(int x=0;x<8 && x+t.x<W;++x){
            int v=t.z*WH+(y+t.y)*W+x+t.x,k=8*y+x;
            t.vertex[k]=v;index[v]=i;bit[v]=k;
        }
    }
    #pragma omp parallel for num_threads(threads)
    for(int n=0;n<N;++n){
        int root=nets[n].root;simple[n].resize(V);
        for(int v=0;v<V;++v)simple[n][v]=unit*(abs(px[v]-px[root])+abs(py[v]-py[root]))+via*abs(pz[v]-pz[root]);
    }
}
namespace {
using Word=uint64_t;
constexpr Word left=0x0101010101010101ULL,right=left<<7,top=255,bottom=top<<56;
constexpr Word rim[]={left,right,top,bottom};
inline Word inside(Word b,int k){
    switch(k){case 0:return (b&~left)>>1;case 1:return (b&~right)<<1;
        case 2:return (b&~top)>>8;default:return (b&~bottom)<<8;}
}
inline Word outside(Word b,int k){
    switch(k){case 0:return (b&left)<<7;case 1:return (b&right)>>7;
        case 2:return (b&top)<<56;default:return (b&bottom)>>56;}
}
}
int TileWave::search(Worker& w,int n,const Edges& sources,int target,int cap,const OpenNeighbors& view,
                     const VacancyMenu* menu,int divisor){
    int nt=grid.tiles.size(),root=nets[n].root;
    if(cap<0)return -1;
    if(!nt || size_t(cap+1)*nt>2500000)return -2;
    const auto& simple=grid.simple[n];
    if(simple[target]>cap)return -1;
    if(tag>UINT32_MAX-131072){fill(distance.begin(),distance.end(),0);tag=1;}
    tag+=65536;
    if(++epoch==0){fill(state.begin(),state.end(),State{});epoch=1;}
    size_t slots=size_t(cap+1)*nt;
    if(pending.size()<slots)pending.resize(slots);
    if(int(lists.size())<=cap)lists.resize(cap+1);
    auto get=[&](int id)->State&{
        auto& s=state[id];
        if(s.epoch==epoch)return s;
        s={};s.epoch=epoch;
        const auto& tile=grid.tiles[id];
        const int x=px[root]-tile.x,y=py[root]-tile.y;
        auto columns=[](int k)->Word{return ((Word(1)<<clamp(k,0,8))-1)*left;};
        auto rows=[](int k)->Word{return k<=0?0:k>=8?~Word(0):(Word(1)<<(8*k))-1;};
        s.toward[0]=~columns(x+1);s.toward[1]=columns(x);
        s.toward[2]=~rows(y+1);s.toward[3]=rows(y);
        s.toward[4]=tile.z>pz[root]?~Word(0):0;s.toward[5]=tile.z<pz[root]?~Word(0):0;
        for(int k=0;k<64;++k){
            int v=tile.vertex[k];
            if(v>=0 && view.open[repairGrid.index[v]]){
                s.open|=Word(1)<<k;
                if(menu && w.a.owner[v]>=0 && w.a.owner[v]!=n)s.foreign|=Word(1)<<k;
            }
        }
        return s;
    };
    auto seed=[&](int v){get(grid.index[v]).seeds|=Word(1)<<grid.bit[v];};
    if(menu)seed(root);else for(auto [v,p]:sources)seed(v);
    int best=cap+1,highest=0;
    auto put=[&](int id,int key,Word bits){
        if(!bits || id<0 || key>cap || key>best)return;
        auto& s=get(id);bits&=(s.open|s.seeds)&~s.closed;
        if(!bits)return;
        auto& slot=pending[size_t(key)*nt+id];
        if(!slot)lists[key].push_back(id);
        slot|=bits;highest=max(highest,key);
    };
    put(grid.index[target],simple[target],Word(1)<<grid.bit[target]);
    for(int key=simple[target];key<=highest && key<=best;++key){
        auto& jobs=lists[key];
        while(!jobs.empty()){
            int id=jobs.back();jobs.pop_back();
            auto& slot=pending[size_t(key)*nt+id];
            auto& s=state[id];const auto& t=grid.tiles[id];
            Word bits=slot&~s.closed;slot=0;
            if(!bits)continue;
            if(ld[t.z]==grid.unit){
                Word frontier=bits;
                // All steps toward the root on a minimum-delay layer have
                // zero reduced cost. Saturate them inside the tile together.
                while(frontier){
                    Word next=0,depart=frontier&s.open&~s.foreign;
                    for(int j=0;j<4;++j)next|=inside(depart&s.toward[j],j);
                    frontier=next&(s.open|s.seeds)&~(s.closed|bits);bits|=frontier;
                }
            }
            s.closed|=bits;
            for(Word f=bits;f;f&=f-1){
                int k=__builtin_ctzll(f),v=t.vertex[k],d=key-simple[v];distance[v]=tag+d;
                if((s.seeds>>k)&1)best=min(best,d+(menu?0:w.groupDepth[v]));
            }
            Word regular=bits&s.open&~s.foreign;
            for(int j=0;j<6;++j){
                int cost=j<4?ld[t.z]:via,delta=j<4?grid.unit:via;
                for(int sign:{-1,1}){
                    Word part=regular&(sign<0?s.toward[j]:~s.toward[j]);
                    if(!part)continue;
                    int next=key+cost+sign*delta;
                    if(j<4){
                        if(next!=key)put(id,next,inside(part,j));
                        if(part&rim[j])put(t.next[j],next,outside(part,j));
                    }else put(t.next[j],next,part);
                }
            }
            for(Word f=bits&s.foreign;f;f&=f-1){
                int u=t.vertex[__builtin_ctzll(f)],owner=w.a.owner[u];
                int entry=1+menu->releaseCost[u]/divisor;
                for(int j=0;j<6;++j){
                    auto [v,c]=rotatedSteps[u][j];if(v<0)continue;
                    int next=key+c+simple[v]-simple[u]+(w.a.owner[v]!=owner?entry:0);
                    put(grid.index[v],next,Word(1)<<grid.bit[v]);
                }
            }
        }
    }
    for(int k=max(0,best+1);k<=highest;++k){
        for(int id:lists[k])pending[size_t(k)*nt+id]=0;
        lists[k].clear();
    }
    return best<=cap?best:-1;
}
}
