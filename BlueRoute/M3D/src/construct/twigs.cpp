// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/config/config.hpp"
#include "routing/construct/planning.hpp"
#include "routing/construct/skeleton.hpp"
#include "routing/core/geometry.hpp"
#include "routing/core/math.hpp"
#include "routing/schedule/clock.hpp"
#include "routing/search/cut.hpp"

namespace routing {

 // Plan compatible leaf attachments in one batch, while the remaining
 // twigs are still uncommitted. Only the chosen disjoint paths are installed.
void SkeletonBuilder::packTwigs(const vector<int>&order,const vector<Ptr>&skeleton,int id,double limit,int wave){
   struct Choice{int n,t,gain;vector<int>path;};
   vector<Choice> choices;vector<int> orderChoice,best,mark(V),done(V);
   int savedShare=share,savedWrong=wrong,savedWire=wire,savedVia=viaExtra,savedPressure=pressure;
   vector<int> postponed(V,-1);
   for(int n:order)for(int t:nets[n].sink){
     vector<int> estimates;
     for(auto d:donors){
       int depth=d->pilotDepth[t];
       estimates.push_back(depth<0?lower(nets[n].root,t)+105:depth);
     }
     if(!estimates.empty()){
       sort(estimates.begin(),estimates.end());
       postponed[t]=estimates[estimates.size()/2];
     }
   }
   auto remember=[&](int n,int t,vector<int> path){
     int length=0,outer=0;
     for(size_t k=1;k<path.size();k++){
       int v=path[k],p=path[k-1];
       length+=delay(v,p);
       outer+=pz[v]==pz[p] && dieLayer(pz[v]);
     }
     int depth=a.depth[path[0]],ideal=lower(nets[n].root,t);
     int excess=depth+length-ideal,unshared=lower(path[0],t);
     int benefit=24-excess+(unshared*(7))/10;

     if(postponed[t]>=0){
       int excessLater=clamp(postponed[t]-ideal,0,135);
       benefit=24+(benefit-24)/2+excessLater*3/4-excess/2;
     }
     benefit-=outer*2;
     if(benefit>0)choices.push_back({n,t,benefit,move(path)});
   };
   for(int n:order)if(skeleton[n]){
     for(auto [v,p]:skeleton[n]->edges)altParent[v]=p;
     for(int t:nets[n].sink)if(a.owner[t]!=n){
       vector<int> path{t};int v=t;
       while(a.owner[v]<0 && altParent[v]>=0){v=altParent[v];path.push_back(v);}
       if(a.owner[v]!=n)continue;
       reverse(path.begin(),path.end());remember(n,t,move(path));
     }
   }
   for(int n:order)if(!gateRoutes[n].empty() && a.owner[gateRoutes[n].back()]!=n){
     bool free=true;
     for(size_t j=1;j<gateRoutes[n].size();j++)if(a.owner[gateRoutes[n][j]]>=0){free=false;break;}
     if(free)remember(n,gateRoutes[n].back(),gateRoutes[n]);
   }
   // Each pilot grew from one of this invocation's reserved trunk layouts.
   // Follow only the suffix between the sink and the current tree; its
   // interior must be free on the current scaffold, including reservations.
   for(const auto donor:donors)for(int n:order){
     const auto tree=donor->pilot[n];
     if(!tree)continue;
     for(auto [v,p]:tree->edges)altParent[v]=p;
     for(int t:nets[n].sink){
       if(a.owner[t]==n || !binary_search(donor->pilotSinks.begin(),donor->pilotSinks.end(),t))continue;
       vector<int> path{t};int v=t;
       while(a.owner[v]<0 && !excluded(v,n) && altParent[v]>=0){
         v=altParent[v];path.push_back(v);
       }
       if(a.owner[v]!=n)continue;
       reverse(path.begin(),path.end());remember(n,t,move(path));
     }
   }
   // A physical A* option and one replacement around its most contended
   // interior cell use two of the ordinary menu slots. The replacement may
   // add at most two via delays. Existing wires remain hard obstacles.
   const int menuSlots=clamp(config.PHYSMENU,0,2);
   if(menuSlots){
     for(int n:order)for(int t:nets[n].sink){
       if(a.owner[t]==n)continue;
       int pivot=-1,bestPhysical=INT_MAX;
       for(int pass=0;pass<menuSlots;pass++){
         q.reset();
         for(auto [v,p]:a.trees[n]->edges)
           q.push(v,-1,a.depth[v],lower(v,t));
         int u;
         while((u=q.pop())>=0 && u!=t){
           if(pass && q.d[u]+lower(u,t)>bestPhysical+2*via)break;
           for(int j=0;j<6;j++){
             int k=(j+id+3*pass)%6,v=adj[u][k];
             if(v<0 || v==pivot || a.owner[v]>=0 || excluded(v,n) || q.closed[v]==q.epoch)continue;
             q.push(v,u,q.d[u]+delay(u,v),lower(v,t));
           }
         }
         if(u!=t || (pass && q.d[t]>bestPhysical+2*via))break;
         vector<int> path;for(int v=t;v>=0;v=q.par[v])path.push_back(v);
         reverse(path.begin(),path.end());
         if(!pass){
           bestPhysical=q.d[t];int pressure=-1;
           for(size_t i=1;i+1<path.size();i++){
             int v=path[i],c=v%WH;
             if(pin[v]>=0 || envelopes[n].pinDistance[c]<=2)continue;
             int traffic=demand[c][0]+demand[c][1];
             if(traffic>pressure){pressure=traffic;pivot=v;}
           }
         }
         remember(n,t,move(path));
         if(pivot<0)break;
       }
     }
   }
   drawTracks=true;
   for(int variant=menuSlots;variant<config.VARIANTS;variant++){
     for(auto &cost:trackNoise)cost={rnd(22),rnd(22)};
     wrong=8+rnd(28);wire=rnd(15);viaExtra=rnd(32);pressure=rnd(7);share=6+rnd(3);
     prepareGuide();
     if(config.TWIGTASKS && building && !geom){
       vector<TwigJob> jobs;batchTwigs(order,jobs);
       for(auto& job:jobs)if(!job.path.empty())remember(job.n,job.t,move(job.path));
     }else for(int n:order)for(int t:nets[n].sink){
       if(a.owner[t]==n)continue;
       ++sseq;++rseq;++bseq;vector<int> path;
       if(!attachPath(n,t,1,false,path))continue;
       remember(n,t,move(path));
     }
     if(seconds()>limit)break;
   }
   drawTracks=false;
   share=savedShare;wrong=savedWrong;wire=savedWire;viaExtra=savedVia;pressure=savedPressure;prepareGuide();
   orderChoice.resize(choices.size());iota(orderChoice.begin(),orderChoice.end(),0);
   // For each unplaced sink, track the choices still disjoint from the
   // tentative batch. Inserting a twig costs the loss of the best surviving
   // alternative for each affected sink, charged once per sink.
   struct Menu{vector<int> choice;};
   struct Hit{int menu;unsigned bits;};
   vector<Menu> menus;
   vector<int> targetMenu(V,-1),which(choices.size());
   vector<unsigned> bit(choices.size());
   vector<vector<int>> through(V);
   for(int j:orderChoice){
     const auto &c=choices[j];
     int &m=targetMenu[c.t];
     if(m<0){m=menus.size();menus.push_back({});}
     auto &v=menus[m].choice;
     which[j]=m;
     if(v.size()<31){bit[j]=1u<<v.size();v.push_back(j);}
     for(size_t k=1;k<c.path.size();k++)through[c.path[k]].push_back(j);
   }
   vector<vector<Hit>> hits(choices.size());
   vector<unsigned> overlap(menus.size()),full(menus.size());
   vector<int> changed;
   for(int m=0;m<(int)menus.size();m++)full[m]=(1u<<menus[m].choice.size())-1;
   for(int j:orderChoice){
     const auto &c=choices[j];
     for(size_t k=1;k<c.path.size();k++)for(int other:through[c.path[k]]){
       int m=which[other];if(m==which[j] || !bit[other])continue;
       if(!overlap[m])changed.push_back(m);
       overlap[m]|=bit[other];
     }
     for(int m:changed){hits[j].push_back({m,overlap[m]});overlap[m]=0;}
     changed.clear();
   }
   auto menuValue=[&](int m,unsigned mask){
     int value=0;
     while(mask){
       int idx=__builtin_ctz(mask);mask&=mask-1;
       value=max(value,choices[menus[m].choice[idx]].gain);
     }
     return value;
   };
   int bestScore=-1;
   for(int trial=1;trial<=24;trial++){
     vector<float> key(choices.size());
     for(int j:orderChoice){const auto &c=choices[j];
       key[j]=c.gain*(.65+.001*rnd(800))/routePow(double(c.path.size()),.24+.1*(trial%5));}
     sort(orderChoice.begin(),orderChoice.end(),[&](int i,int j){return key[i]>key[j];});
     vector<int> list;int score=0;
     vector<unsigned> available=full;
     for(int first:orderChoice){
       int j=first;
       if(trial%3 && done[choices[j].t]!=trial){
         int m=which[j];unsigned mask=available[m];if(!mask)continue;
         int bestChoice=-1,bestUtility=-10000000;
         while(mask){
           int k=menus[m].choice[__builtin_ctz(mask)];mask&=mask-1;
           int loss=0;
           for(auto h:hits[k]){
             unsigned old=available[h.menu],left=old&~h.bits;
             if(left!=old)loss+=menuValue(h.menu,old)-menuValue(h.menu,left);
           }
           int utility=8*choices[k].gain-(2+trial%6)*loss;
           if(utility>bestUtility){bestUtility=utility;bestChoice=k;}
         }
         j=bestChoice;
       }
       const auto &c=choices[j];if(done[c.t]==trial)continue;
       bool fit=true;for(size_t k=1;k<c.path.size();k++)if(mark[c.path[k]]==trial){fit=false;break;}
       if(!fit)continue;
       list.push_back(j);score+=c.gain;done[c.t]=trial;
       if(trial%3){
         available[which[j]]=0;
         for(auto h:hits[j])available[h.menu]&=~h.bits;
       }
       for(size_t k=1;k<c.path.size();k++)mark[c.path[k]]=trial;
     }
     if(score>bestScore){bestScore=score;best=move(list);}
   }
   // Try exchanges within the uncommitted plan, then greedily fill the
   // newly available space. No installed tree participates in this search.
   vector<int> at(V,-1),byTarget(V,-1);vector<char> chosen(choices.size());
   auto install=[&](int j,int sign){
     auto &c=choices[j];chosen[j]=sign>0;int owner=sign>0?j:-1;
     byTarget[c.t]=owner;for(size_t k=1;k<c.path.size();k++)at[c.path[k]]=owner;
   };
   for(int j:best)install(j,1);
   for(int round=0;round<4;round++){
     shuffle(orderChoice.begin(),orderChoice.end(),rng);
     for(int j:orderChoice)if(!chosen[j]){
       auto &c=choices[j];vector<int> conflicts;
       auto add=[&](int k){if(k>=0 && find(conflicts.begin(),conflicts.end(),k)==conflicts.end())conflicts.push_back(k);};
       add(byTarget[c.t]);
       for(size_t k=1;k<c.path.size();k++)add(at[c.path[k]]);
       int loss=0;for(int k:conflicts)loss+=choices[k].gain;
       if(loss>=c.gain)continue;
       for(int k:conflicts)install(k,-1);install(j,1);
     }
   }
   // Find compatible alternatives jointly for the few planned paths hit by
   // a promising new option. Installed wires remain fixed throughout.
   for(auto &menu:menus)stable_sort(menu.choice.begin(),menu.choice.end(),
      [&](int i,int j){return choices[i].gain>choices[j].gain;});
   auto clearOfPlan=[&](int j){
     auto &path=choices[j].path;
     for(size_t k=1;k<path.size();k++)if(at[path[k]]>=0)return false;
     return true;
   };
   for(int pass=0;pass<2;pass++){
     shuffle(orderChoice.begin(),orderChoice.end(),rng);
     for(int j:orderChoice){
       if(chosen[j])continue;
       auto &c=choices[j];vector<int> old;
       auto add=[&](int q){if(q>=0 && find(old.begin(),old.end(),q)==old.end())old.push_back(q);};
       add(byTarget[c.t]);
       for(size_t k=1;k<c.path.size();k++)add(at[c.path[k]]);
       if(old.size()>5)continue;
       int before=0;vector<int> affected;
       for(int q:old){
         before+=choices[q].gain;install(q,-1);
         if(choices[q].t!=c.t)affected.push_back(which[q]);
       }
       install(j,1);
       vector<int> bestRepair,stack,upper(affected.size()+1);
       for(int i=(int)affected.size()-1;i>=0;i--)
         upper[i]=upper[i+1]+choices[menus[affected[i]].choice[0]].gain;
       int bestGain=before,nodes=180;
       auto search=[&](auto&&self,int idx,int gain)->void{
         if(nodes--<=0 || gain+upper[idx]<=bestGain)return;
         if(idx==(int)affected.size()){bestGain=gain;bestRepair=stack;return;}
         for(int q:menus[affected[idx]].choice){
           if(gain+choices[q].gain+upper[idx+1]<=bestGain)break;
           if(!clearOfPlan(q))continue;
           install(q,1);stack.push_back(q);
           self(self,idx+1,gain+choices[q].gain);
           stack.pop_back();install(q,-1);
           if(nodes<=0)break;
         }
         self(self,idx+1,gain);
       };
       search(search,0,c.gain);
       if(bestGain>before){for(int q:bestRepair)install(q,1);}
       else{install(j,-1);for(int q:old)install(q,1);}
     }
   }
   // Resolve an outstanding leaf against alternative paths of up to two
   // speculative neighbours. No installed tree is removed for these trials.
   // All three paths are hard obstacles for the next decision once retained.
   auto pathCost=[&](const Choice &c){
     int cost=4*a.depth[c.path[0]];
     for(size_t k=1;k<c.path.size();k++){
       int v=c.path[k],p=c.path[k-1];
       cost+=4*delay(v,p)+(pz[v]==pz[p] && dieLayer(pz[v])?5:0);
     }
     return cost;
   };
   auto detour=[&](int n,int t,Choice &next){
     ++sseq;++rseq;++bseq;
     if(!attachPath(n,t,1,false,next.path))return false;
     next.n=n;next.t=t;next.gain=0;return true;
   };
   vector<int> pending;
   for(int m=0;m<(int)menus.size();m++)if(byTarget[choices[menus[m].choice[0]].t]<0)pending.push_back(m);
   shuffle(pending.begin(),pending.end(),rng);
   provisional=&at;
   for(int m:pending){
     if(seconds()>limit)break;
     int lead=menus[m].choice[0],n=choices[lead].n,t=choices[lead].t;
     if(byTarget[t]>=0)continue;
     int defer=4*(lower(nets[n].root,t)+24+lower(nets[n].root,t)/3);
     Choice direct;
     int winner=defer;
     vector<Choice> keep;vector<int> drop;
     if(detour(n,t,direct) && pathCost(direct)<winner){
       winner=pathCost(direct);keep={move(direct)};
     }
     vector<pair<int,int>> alternatives;
     for(int j:menus[m].choice){
       vector<int> conflicts;
       for(size_t k=1;k<choices[j].path.size();k++){
         int q=at[choices[j].path[k]];
         if(q>=0 && find(conflicts.begin(),conflicts.end(),q)==conflicts.end())conflicts.push_back(q);
       }
       if(conflicts.size()>2)continue;
       alternatives.emplace_back(pathCost(choices[j])+12*conflicts.size(),j);
     }
     sort(alternatives.begin(),alternatives.end());
     int tried=0;
     for(auto [rough,j]:alternatives){
       if(tried++>=2)break;
       const Choice &cand=choices[j];
       int cost=pathCost(cand);
       vector<int> clashes;
       for(size_t k=1;k<cand.path.size();k++){
         int q=at[cand.path[k]];
         if(q>=0 && find(clashes.begin(),clashes.end(),q)==clashes.end())clashes.push_back(q);
       }
       for(int q:clashes){install(q,-1);cost-=pathCost(choices[q]);}
       install(j,1);
       vector<Choice> repairs;
       bool ok=true;
       for(int q:clashes){
         Choice repair;
         if(!detour(choices[q].n,choices[q].t,repair)){ok=false;break;}
         cost+=pathCost(repair);
         for(size_t k=1;k<repair.path.size();k++)at[repair.path[k]]=q;
         repairs.push_back(move(repair));
       }
       for(auto &r:repairs)for(size_t k=1;k<r.path.size();k++)at[r.path[k]]=-1;
       install(j,-1);
       for(int q:clashes)install(q,1);
       if(ok && cost<winner){
         winner=cost;keep=move(repairs);keep.push_back(cand);drop=clashes;
       }
     }
     for(int q:drop)install(q,-1);
     for(auto &c:keep){
       int j=choices.size();choices.push_back(move(c));chosen.push_back(false);install(j,1);
     }
   }
   provisional=nullptr;
   best.clear();for(int j=0;j<(int)choices.size();j++)if(chosen[j])best.push_back(j);
   // In a speculative tree plan an attachment may start at any vertex of
   // its own growing tree. Only the suffix after that vertex consumes space.
   // Its exact driver distance includes the depth of the new attachment site.
   vector<pair<int,int>> plan;
   for(int j:best)plan.emplace_back(j,0);
   const int passes=clamp(config.GROWMENU,0,16);
   if(passes && !choices.empty()){
     vector<vector<int>> byTip(V);
     for(int j=0;j<int(choices.size());j++)byTip[choices[j].t].push_back(j);
     vector<int> tips,deferral(V),owner,depth;
     for(int n:order)for(int t:nets[n].sink)if(a.owner[t]!=n){
       tips.push_back(t);int ideal=lower(nets[n].root,t);
       deferral[t]=postponed[t]<0?ideal+min(100,24+ideal/3):max(ideal+16,postponed[t]+12);
     }
     auto addSuffix=[&](int j,int cut){
       const auto &c=choices[j];
       for(size_t k=cut+1;k<c.path.size();k++){
         int p=c.path[k-1],v=c.path[k];owner[v]=c.n;depth[v]=depth[p]+delay(p,v);
       }
     };
     auto evaluate=[&](){
       int gain=0,covered=0;for(int t:tips)if(owner[t]==pin[t]){
         gain+=deferral[t]-depth[t];covered++;
       }
       return pair<int,int>{gain,covered};
     };
     owner=a.owner;depth=a.depth;
     for(auto [j,cut]:plan)addSuffix(j,cut);
     auto [baseGain,baseCoverage]=evaluate();
     int high=baseGain;vector<int> priority(V);vector<int> orderTips=tips;
     for(int pass=0;pass<passes;pass++){
       owner=a.owner;depth=a.depth;
       for(int t:tips){
         int n=pin[t],ideal=lower(nets[n].root,t);
         priority[t]=(8+deferral[t]-ideal)*(48+rnd(96));
       }
       sort(orderTips.begin(),orderTips.end(),[&](int x,int y){
         return priority[x]!=priority[y]?priority[x]>priority[y]:x<y;
       });
       vector<pair<int,int>> trial;
       for(int t:orderTips){
         if(owner[t]>=0)continue;
         int win=-1,winCut=0,lowest=INT_MAX;
         for(int j:byTip[t]){
           const auto &c=choices[j];int cut=int(c.path.size())-1,tail=0;
           while(cut>0 && owner[c.path[cut]]<0){
             tail+=delay(c.path[cut],c.path[cut-1]);--cut;
           }
           int at=c.path[cut];
           if(owner[at]!=c.n)continue;
           int actual=depth[at]+tail;
           if(actual>deferral[t]+via)continue;
           int newCells=int(c.path.size())-1-cut;
           int value=8*actual+newCells*(pass%4);
           if(value<lowest){lowest=value;win=j;winCut=cut;}
         }
         if(win>=0){trial.emplace_back(win,winCut);addSuffix(win,winCut);}
       }
       auto [gain,covered]=evaluate();++constructionCounters->coalescedTrials;
       if(covered>=baseCoverage && gain>high){plan=move(trial);high=gain;}
     }
     if(high>baseGain){
       ++constructionCounters->coalescedWins;constructionCounters->coalescedGain+=high-baseGain;
       for(auto [j,cut]:plan)constructionCounters->coalescedInterior+=cut>0;
     }
   }
   for(auto [j,cut]:plan){
     const auto &c=choices[j];Edges e=a.trees[c.n]->edges;
     for(size_t k=cut+1;k<c.path.size();k++)e.emplace_back(c.path[k],c.path[k-1]);
     replace(c.n,move(e));forget();
   }
   if(config.DETAIL)fprintf(stderr,"planned %zu leaf attachments\n",best.size());
 }

} // namespace routing
