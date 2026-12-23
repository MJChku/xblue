// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/refine/vacancy_choices.hpp"
#include "routing/refine/weave.hpp"

namespace routing {
namespace {
uint64_t fingerprint(const Tree& tree){
    uint64_t h=0;
    for(auto [v,p]:tree.edges){
        uint64_t edge=(uint64_t(v)<<32)|uint32_t(p);
        edge=(edge^(edge>>30))*0xbf58476d1ce4e5b9ULL;
        h+=edge^(edge>>27);
    }
    return h;
}
}
void VacancyChoices::build(const VacancyMenu& menu,const Forest& base){
    for(auto& r:rows)r.clear();
    auto add=[&](int n,const Ptr& t){
        auto& r=rows[n];
        if(r.size()==64)return;
        uint64_t key=fingerprint(*t);
        for(auto& prior:r)if(prior.fingerprint==key)return;
        r.push_back({t,key,{}});
    };
    for(int n=0;n<N;++n){
        add(n,base[n]);
        for(auto& o:menu.offers[n])add(n,o.tree);
        for(auto& t:menu.sampled[n])add(n,t);
    }
    for(auto& r:menu.responses)for(auto& [n,t]:r)add(n,t);
    for(auto& site:cells)site.clear();
    for(int n=0;n<N;++n){
        auto& r=rows[n];
        stable_sort(r.begin()+1,r.end(),[](auto& a,auto& b){return a.tree->score<b.tree->score;});
        for(size_t i=0;i<r.size();++i)for(auto [v,p]:r[i].tree->edges){
            auto& owners=cells[v];
            if(owners.empty() || owners.back().net!=n)owners.push_back({n,0});
            owners.back().mask|=uint64_t(1)<<i;
        }
    }
}
void VacancyChoices::conflicts(int n){
    vector<uint64_t> seen(N);
    for(auto& c:rows[n]){
        for(auto [v,p]:c.tree->edges)for(auto clash:cells[v])if(clash.net!=n)seen[clash.net]|=clash.mask;
        for(int m=0;m<N;++m)if(seen[m]){c.conflicts.push_back({m,seen[m]});seen[m]=0;}
    }
}
namespace {
// A trial changes one selected tree and at most five more owners. Every
// geometry test is a precomputed intersection of two immutable routes.
struct Trial {
    const VacancyChoices& bank;
    Worker& w;
    vector<int> selected=vector<int>(N);
    vector<uint64_t> banned=vector<uint64_t>(N);
    vector<int> pending;int nodes=0,slack=0;
    vector<pair<int,uint64_t>> undo;
    bool stage(int pos,int choice,int delta){
        if(--nodes<0)return false;
        int n=pending[pos];
        uint64_t bit=uint64_t(1)<<choice;
        if(banned[n]&bit)return false;
        const auto& c=bank.rows[n][choice];
        int old=selected[n];
        delta+=c.tree->score-bank.rows[n][old].tree->score;
        selected[n]=choice;
        int len=pending.size(),mark=undo.size();
        bool ok=true;
        for(auto clash:c.conflicts){
            int m=clash.net;
            if((banned[m]&clash.mask)!=clash.mask){
                undo.emplace_back(m,banned[m]);banned[m]|=clash.mask;
            }
            if(!((uint64_t(1)<<selected[m])&clash.mask))continue;
            auto it=find(pending.begin(),pending.end(),m);
            if(it<pending.begin()+pos+1){ok=false;break;}
            if(it==pending.end()){
                if(pending.size()>=6){ok=false;break;}
                pending.push_back(m);
            }
        }
        if(ok && pos+1==(int)pending.size())ok=delta<=slack;
        else if(ok){
            int m=pending[pos+1];
            ok=false;
            const auto& r=bank.rows[m];
            uint64_t valid=~banned[m];
            if(r.size()<64)valid&=(uint64_t(1)<<r.size())-1;
            while(valid && nodes>0 && !ok){
                int i=__builtin_ctzll(valid);
                // Keep the incumbent as option zero for collision masks.
                // Among replacements prefer low delay, occasionally use a
                // different feasible geometry before descending.
                if((valid&(valid-1)) && w.rnd(4)==0)i=__builtin_ctzll(valid&(valid-1));
                valid&=~(uint64_t(1)<<i);
                ok=stage(pos+1,i,delta);
            }
        }
        while((int)undo.size()>mark){auto [m,mask]=undo.back();undo.pop_back();banned[m]=mask;}
        pending.resize(len);
        if(!ok)selected[n]=old;
        return ok;
    }
};
}
Forest VacancyChoices::walk(Worker& w,const Forest& base,long long& tried,long long& kept) const {
    Trial trial{*this,w};
    vector<int> order(N);iota(order.begin(),order.end(),0);
    Forest best=base,local=base;
    for(int sweep=0;sweep<14;++sweep){
        shuffle(order.begin(),order.end(),w.rng);
        for(int n:order){
            int count=rows[n].size();if(count<2)continue;
            int i=w.rnd(count);
            if(w.rnd(3))i=min(i,w.rnd(count));
            if(i==trial.selected[n])continue;
            trial.pending={n};trial.nodes=48;trial.slack=(sweep%4==3)?0:w.rnd(10);
            ++tried;
            if(trial.stage(0,i,0))++kept;
            workClock.units+=48-trial.nodes;
        }
        for(int n=0;n<N;++n)local[n]=rows[n][trial.selected[n]].tree;
        Forest mixed;
        if(weave(best,local,mixed)>0)best=move(mixed);
        if(treeTotal(local)<treeTotal(best))best=local;
    }
    return best;
}
}
