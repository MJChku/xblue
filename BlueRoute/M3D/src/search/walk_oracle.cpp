// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/search/walk_oracle.hpp"
#include "routing/refine/vacancy_menu.hpp"

namespace routing {
void SuffixOracle::build(const Worker& w,int n,int t,int cap,const VacancyMenu* menu){
    original=nullptr;floor=INT_MAX;simple=config.WALKFAST==12;
    if(!walkBounds)return;
    const auto& ref=(menu?walkBounds->request:walkBounds->physical)[t];
    if(cap<0 || ref.limit<cap)return;
    original=ref.distance.data();int root=nets[n].root;rootBound=atlas.origin[root];
    if(labels.size()!=size_t(V) || ++epoch==0){labels.assign(V,{});epoch=1;}
    if((menu && requestOnReference) || (!menu && sampleOnReference))return;
    if(int(head.size())<=cap)head.resize(cap+1);
    fill_n(head.begin(),cap+1,-1);tickets.clear();
    auto allowed=[&](int v){
        int m=w.a.owner[v];
        if(pin[v]>=0 && pin[v]!=n)return false;
        if(menu)return m<0 || m==n || (m==menu->owner[v] && menu->releaseCost[v]!=INT_MAX);
        return m<0 || w.groupIndex[m]>=0;
    };
    int low=cap+1,hi=-1;
    auto push=[&](int v,int d,int key){
        simple=false;labels[v]={epoch,d};int j=tickets.size();tickets.push_back({v,head[key]});
        head[key]=j;low=min(low,key);hi=max(hi,key);
    };
    auto it=ref.portals.begin(),end=ref.portals.end();
    int left=max(64,2*(1+abs(px[t]-px[root])+abs(py[t]-py[root])+L));
    for(;;){
        while(low<=hi && head[low]<0)++low;
        int next=low<=hi?low:cap+1;
        // A previously blocked cell is the last opening on a new suffix.
        // Process seed bounds and improved labels in the same A* order.
        if(it!=end && it->key<=cap && it->key<=next){
            auto b=*it++;
            if(allowed(b.v) && (labels[b.v].epoch!=epoch || b.tail<labels[b.v].cost))
                push(b.v,b.tail,b.key);
            continue;
        }
        if(next>cap)return;
        if(left==0){floor=next;return;}
        auto ticket=tickets[head[low]];head[low]=ticket.next;
        int u=ticket.v,d=labels[u].cost;
        if(d<0)continue;
        --left;labels[u].cost=~d;
        for(int j=0;j<6;++j){
            auto [v,step]=rotatedSteps[u][j];
            if(v<0)continue;
            int g=d+step;
            if(g>=original[v] || (labels[v].epoch==epoch && g>=labels[v].cost))continue;
            int key=g+rootBound[atlas.offset[v]];
            if(key<=cap && allowed(v))push(v,g,key);
        }
    }
}
}
