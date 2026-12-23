// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/search/walk_search.hpp"
#include "routing/refine/vacancy_menu.hpp"

namespace routing {
namespace {
struct Side {
    struct Cell {unsigned epoch=0;int dist=0,parent=-1;};
    vector<Cell> cell;
    vector<int> head;
    vector<PackedWave::Ticket> tickets;
    unsigned epoch=0;
    int low,high,queued;
    void reset(int cap) {
        if(cell.size()!=size_t(V))cell.assign(V,Cell{});
        if(++epoch==0){fill(cell.begin(),cell.end(),Cell{});epoch=1;}
        if(int(head.size())<cap+1)head.resize(cap+1);
        fill_n(head.begin(),cap+1,-1);
        low=INT_MAX;high=-1;queued=0;tickets.clear();
    }
    void push(int v,int p,int d,int key) {
        cell[v]={epoch,d,p};
        int idx=tickets.size();tickets.push_back({v,head[key]});
        head[key]=idx;low=min(low,key);high=max(high,key);++queued;
    }
    void advance(){while(low<=high && head[low]<0)++low;}
    int pop(){
        auto t=tickets[head[low]];head[low]=t.next;--queued;
        return t.v;
    }
    int label(int v)const{
        if(cell[v].epoch!=epoch)return INT_MAX;
        int d=cell[v].dist;return d>=0?d:~d;
    }
};
struct Scratch {Side side[2];};
thread_local Scratch scratch;

template<bool request>
bool search(Worker& w,int n,const Edges& sources,int t,int cap,int rot,
            const VacancyMenu* menu,int divisor,vector<int>* path) {
    int root=nets[n].root,H0=lower(root,t);
    if(cap<H0)return false;
    auto& f=scratch.side[0];auto& b=scratch.side[1];
    // Triangle inequality makes both reduced edge costs nonnegative.
    // Include H0 so both queue keys are nonnegative. g+h<=cap bounds
    // either reduced key by 2*cap+H0.
    f.reset(2*cap+H0);b.reset(2*cap+H0);
    const int *toTarget=atlas.origin[t],*toRoot=atlas.origin[root];
    auto insertSource=[&](int v,int d){
        int h=toTarget[atlas.offset[v]];
        if(d+h<=cap)f.push(v,-1,d,2*d+h-toRoot[atlas.offset[v]]+H0);
    };
    if constexpr(request)insertSource(root,0);
    else for(auto [v,p]:sources)insertSource(v,w.groupDepth[v]);
    b.push(t,-1,0,2*H0);
    int best=cap+1,meet=-1;
    uint64_t pops=0;
    while(true){
        f.advance();b.advance();
        if(f.low>f.high || b.low>b.high || f.low+b.low>=2*(best+H0))break;
        bool reverse=b.queued<f.queued;
        Side& a=reverse?b:f;
        Side& other=reverse?f:b;
        int u=a.pop(),du=a.cell[u].dist;
        if(du<0)continue;
        a.cell[u].dist=~du;++pops;
        int ownerU=w.a.owner[u];
        // Retained prefix vertices are legal departure points; a reverse
        // wave may meet one, but must not enter it from its predecessor.
        if constexpr(!request)if(reverse && w.groupBan[u]==w.banStamp)continue;
        for(int j=0;j<6;++j){
            auto step=rotatedSteps[u][j+rot];
            int v=step.to;
            if(v<0)continue;
            int d=du+step.cost;
            auto& next=a.cell[v];
            if(next.epoch==a.epoch && next.dist<=d)continue;
            int m=w.a.owner[v];
            if constexpr(request){
                if(pin[v]>=0 && pin[v]!=n)continue;
                if(m>=0 && m!=n && (m!=menu->owner[v] || menu->releaseCost[v]==INT_MAX))continue;
                int entering=reverse?ownerU:m;
                if(m!=ownerU && entering>=0 && entering!=n){
                    d+=1+menu->releaseCost[reverse?u:v]/divisor;
                    if(next.epoch==a.epoch && next.dist<=d)continue;
                }
            }else{
                if(w.groupBan[v]==w.banStamp){
                    if(reverse && f.cell[v].epoch==f.epoch && f.cell[v].parent==-1){
                        int total=d+f.label(v);
                        if(total<best){best=total;meet=v;b.cell[v]={b.epoch,d,u};}
                    }
                    continue;
                }
                if((pin[v]>=0 && pin[v]!=n) || (m>=0 && w.groupIndex[m]<0))continue;
            }
            int offset=atlas.offset[v],hr=toRoot[offset],ht=toTarget[offset];
            if(d+(reverse?hr:ht)>=best)continue;
            int key=2*d+(reverse?hr-ht:ht-hr)+H0;
            a.push(v,u,d,key);
            if(other.cell[v].epoch==other.epoch){
                int total=d+other.label(v);
                if(total<best){best=total;meet=v;}
            }
        }
    }
    workClock.units+=pops+1;
    if(meet<0)return false;
    if constexpr(request){
        for(int v=b.cell[meet].parent;v>=0;v=b.cell[v].parent)path->push_back(v);
        reverse(path->begin(),path->end());
        for(int v=meet;v>=0;v=f.cell[v].parent)path->push_back(v);
    }else{
        if(w.boundedCells.empty())w.boundedCells.resize(repairGrid.size);
        for(int v=meet;f.cell[v].parent>=0;v=f.cell[v].parent){
            int p=f.cell[v].parent;
            w.boundedCells[repairGrid.index[v]]={0,~f.label(v),repairGrid.index[p]};
        }
        int d=f.label(meet);
        for(int p=meet,v=b.cell[p].parent;v>=0;p=v,v=b.cell[p].parent){
            d+=delay(v,p);
            w.boundedCells[repairGrid.index[v]]={0,~d,repairGrid.index[p]};
        }
    }
    return true;
}
}

bool meetPath(Worker& w,int n,const Edges& sources,int t,int cap,int rotation,
              const VacancyMenu* menu,int divisor,vector<int>* path) {
    if(menu)return search<true>(w,n,sources,t,cap,rotation,menu,divisor,path);
    return search<false>(w,n,sources,t,cap,rotation,nullptr,1,nullptr);
}
}
