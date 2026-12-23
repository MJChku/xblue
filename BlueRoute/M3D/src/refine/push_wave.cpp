// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/config/config.hpp"
#include "routing/construct/planning.hpp"
#include "routing/core/geometry.hpp"
#include "routing/refine/push.hpp"

namespace routing {

template<bool COMPACT>
bool DirectedPush::tubeDP(int n,int l,int r,int price,vector<int>&path){
   if(r-l<2 || r-l>(int)a.trees[n]->edges.size()*2/3 || r-l>54)return false;
   int u=fullTrail[l],v=fullTrail[r],dim=abs(px[u]-px[v])>=abs(py[u]-py[v])?0:1;
   if(w.rnd(5)==0)dim=1-dim;
   int cross=1-dim,step=dim?W:1,trans=cross?W:1,s=coord(u,dim),t=coord(v,dim),sgn=t>=s?1:-1;
   int rows=1+abs(t-s),lo=coord(u,cross),hi=lo,reach=1+w.rnd(5);
   vector<int> left(rows,1000000),right(rows,-1);
   ++ribbonEpoch;
   for(int i=l;i<=r;i++){
     int p=fullTrail[i],row=(coord(p,dim)-s)*sgn,h=coord(p,cross);
     ribbonTag[p]=ribbonEpoch;lo=min(lo,h);hi=max(hi,h);
     if(row>=0 && row<rows){left[row]=min(left[row],h);right[row]=max(right[row],h);}
   }
   lo=max(0,lo-reach);hi=min((cross?H:W)-1,hi+reach);
   int width=hi-lo+1,pitch=width*L,sites=rows*pitch;
   if(sites>3800)return false;
   constexpr int inf=30000000;
   ribbonDist.assign(sites,inf);ribbonPred.resize(sites);ribbonCell.resize(sites);ribbonFee.resize(sites);
   int previousFirst=0,previousLast=width-1;
   for(int i=0;i<rows;i++){
     int at=i*pitch,axial=s+sgn*i;
     int first=0,last=width-1;
     if constexpr(COMPACT){
       first=max(0,left[i]-reach-lo);last=min(width-1,right[i]+reach-lo);
     }
     for(int j=first;j<=last;j++)for(int z=0;z<L;z++){
       int index=at+j*L+z,h=j+lo,site=step*axial+trans*h+WH*z,m=a.owner[site];int fee=0;
       ribbonCell[index]=site;
       if((!COMPACT && (h<left[i]-reach || h>right[i]+reach)) || wClaim[site]==waveGen ||
          (pin[site]>=0 && site!=u && site!=v) || (m==n && ribbonTag[site]!=ribbonEpoch))fee=inf;
       else if(m>=0 && m!=n && wMoved[m]!=waveGen)fee=price>=inf?inf:price*max(1,min(4,a.load[site]));
       ribbonFee[index]=fee;
       if(site==u && fee<inf){ribbonDist[index]=0;ribbonPred[index]=-1;}
     }
     auto relax=[&](int dest,int p,int stepCost){
       int base=ribbonDist[p],fee=ribbonFee[dest];
       if constexpr(COMPACT){
         if(base>=ribbonDist[dest] || fee>=inf || stepCost>=ribbonDist[dest]-base)return;
       }else if(fee>=inf || base>=inf)return;
       int a0=ribbonCell[p],b=ribbonCell[dest];
       if(fee && a.owner[a0]==a.owner[b] && (a.parent[a0]==b || a.parent[b]==a0))fee=(fee+2)/3;
       int cost=base+(COMPACT?stepCost:4*delay(a0,b))+fee;
       if(cost<ribbonDist[dest]){ribbonDist[dest]=cost;ribbonPred[dest]=p;}
     };
     if(i){
       for(int j=max(first,previousFirst);j<=min(last,previousLast);j++)for(int z=0;z<L;z++){
         int k=at+j*L+z;relax(k,k-pitch,COMPACT?4*ld[z]:0);
       }
     }
     for(int dir:{1,-1})for(int x=0;x<=last-first;x++){
       int j=dir>0?first+x:last-x,idx=at+j*L;
       if(x)for(int z=0;z<L;z++)relax(idx+z,idx+z-dir*L,COMPACT?4*ld[z]:0);
       for(int z=1;z<L;z++)relax(idx+z,idx+z-1,COMPACT?4*via:0);
       for(int z=L-2;z>=0;z--)relax(idx+z,idx+z+1,COMPACT?4*via:0);
     }
     previousFirst=first;previousLast=last;
   }
   int i=(rows-1)*pitch+(coord(v,cross)-lo)*L+pz[v];
   if(ribbonDist[i]>=inf)return false;
   path.clear();
   for(;i>=0;i=ribbonPred[i])path.push_back(ribbonCell[i]);
   reverse(path.begin(),path.end());return true;
 }

bool DirectedPush::tube(int n,int l,int r,int price,vector<int>&path){
   return config.RIBBONDP?tubeDP<true>(n,l,r,price,path):tubeDP<false>(n,l,r,price,path);
}

void DirectedPush::corridorOptions(int n,const vector<int>&hits,vector<pair<int,Ptr>>&out,int credit){
   int top=hits[0],bot=top;
   for(int v:hits){
     if(!a.interior(v))return;
     if(a.depth[v]<a.depth[top])top=v;if(a.depth[v]>a.depth[bot])bot=v;
   }
   fullTrail.clear();
   for(int v=bot;a.interior(v) && fullTrail.size()<72;v=a.parent[v]){fullTrail.push_back(v);if(v==top)break;}
   if(fullTrail.empty() || fullTrail.back()!=top)return;
   for(int v:hits)if(find(fullTrail.begin(),fullTrail.end(),v)==fullTrail.end())return;
   reverse(fullTrail.begin(),fullTrail.end());
   int extra=2+w.rnd(12);
   for(int i=0;i<extra && a.interior(fullTrail.front());i++)fullTrail.insert(fullTrail.begin(),a.parent[fullTrail.front()]);
   for(int i=0;i<extra && a.interior(fullTrail.back());i++)fullTrail.push_back(a.kid[fullTrail.back()]);
   int left=find(fullTrail.begin(),fullTrail.end(),top)-fullTrail.begin();
   int right=find(fullTrail.begin(),fullTrail.end(),bot)-fullTrail.begin();
   if(!left || right+1>=(int)fullTrail.size())return;
   auto &old=a.trees[n];
   auto submit=[&](int l,int r,const vector<int>&p){
     if(r-l>(int)old->edges.size()*2/3 || p.size()<2 || p.front()!=fullTrail[l] || p.back()!=fullTrail[r])return;
     ++spliceGen;
     for(int j=l+1;j<r;j++)spliceMarks[fullTrail[j]]=spliceGen;
     int blocks=0,c=0,wgt=a.load[fullTrail[r]];
     for(size_t j=1;j<p.size();j++){
       int v=p[j],m=a.owner[v];c+=delay(v,p[j-1]);
       if(wClaim[v]==waveGen || (pin[v]>=0 && pin[v]!=n))return;
       if(j+1==p.size())continue;
       if(m==n && spliceMarks[v]!=spliceGen)return;
       if(m>=0 && m!=n && wMoved[m]!=waveGen)blocks++;
     }
     int delta=wgt*(c-a.depth[fullTrail[r]]+a.depth[fullTrail[l]]);
     if(delta>=credit+12)return;
     int key=delta+3*blocks;
     if(out.size()>5 && out.back().first<=key)return;
     if(any_of(out.begin(),out.end(),[&](auto &o){return o.first==key && o.second->score==old->score+delta;}))return;
     auto t=make_shared<Tree>();t->score=old->score+delta;
     for(auto [v,par]:old->edges){
       if(v==fullTrail[r]){
         for(size_t j=1;j<p.size();j++){t->edges.emplace_back(p[j],p[j-1]);t->space+=spaceCost(p[j],p[j-1]);}
       }else if(spliceMarks[v]!=spliceGen){t->edges.emplace_back(v,par);if(par>=0)t->space+=spaceCost(v,par);}
     }
     out.emplace_back(key,t);++reused;
   };
   for(int attempt=0;attempt<3;attempt++){
     int l=w.rnd(left),r=right+1+w.rnd(fullTrail.size()-right-1);
     vector<int> p;int toll=attempt==0?30000000:attempt==1?6+w.rnd(16):24+w.rnd(80);
     if(tube(n,l,r,toll,p))submit(l,r,p);
   }
   for(int j=0;j<4;j++){
     auto &s=j%2 && !recent[n].empty()?recent[n]:w.archive[n];if(s.empty())continue;
     auto &t=s[w.rnd(s.size())];if(!t || t==old)continue;
     ++altGen;
     for(auto [v,p]:t->edges){altMarks[v]=altGen;altPar[v]=p;}
     int l=left-1,r=right+1;
     while(l>=0 && altMarks[fullTrail[l]]!=altGen)--l;
     while(r<(int)fullTrail.size() && altMarks[fullTrail[r]]!=altGen)++r;
     if(l<0 || r==(int)fullTrail.size())continue;
     vector<int> p;
     for(int v=fullTrail[r];v>=0 && p.size()<88;v=altPar[v]){
       p.push_back(v);if(v==fullTrail[l])break;
     }
     if(p.back()!=fullTrail[l])continue;
     reverse(p.begin(),p.end());submit(l,r,p);
   }
   int l=w.rnd(left),r=right+1+w.rnd(fullTrail.size()-right-1);
   int u=fullTrail[l],v=fullTrail[r];
   auto dist=[](int v,int w){return abs(px[v]-px[w])+abs(py[v]-py[w])+abs(pz[v]-pz[w]);};
   for(int attempt=0;attempt<2;attempt++){
     auto &b=waveBids[w.rnd(waveBids.size())];if(!b.oldTree)continue;
     int us=-1,vs=-1,ub=32,vb=32;
     for(auto [q,p]:b.oldTree->edges)if(wClaim[q]!=waveGen){
       int qa=3*dist(u,q)+w.rnd(6),qb=3*dist(v,q)+w.rnd(6);
       if(qa<ub){ub=qa;us=q;}if(qb<vb){vb=qb;vs=q;}
     }
     if(us<0 || vs<0 || us==vs)continue;
     vector<int> pU{us},pV{vs};
     while(us!=vs && pU.size()+pV.size()<80){
       if(a.depth[us]>=a.depth[vs]){us=a.parent[us];pU.push_back(us);}
       else{vs=a.parent[vs];pV.push_back(vs);}
     }
     if(us!=vs)continue;
     for(int rep=0;rep<4;rep++){
       vector<int> p;++traceGen;appendPoint(p,u);
       int first=w.rnd(3),next=(first+1+w.rnd(2))%3,last=3-first-next;
       for(int dim:{first,next,last})stitch(p,pU[0],dim);
       for(int q:pU)appendPoint(p,q);
       for(auto i=pV.rbegin();i!=pV.rend();++i)appendPoint(p,*i);
       for(int dim:{last,next,first})stitch(p,v,dim);
       submit(l,r,p);
     }
   }
 }

bool DirectedPush::closeWave(int gain,int depth){
   if(gain<=-16 || depth>=64 || waveArea>6000)return false;
   vector<int> hits;int donor=-1;
   for(auto &b:waveBids)for(auto [v,p]:b.next->edges){
     int n=a.owner[v];if(n<0 || wMoved[n]==waveGen)continue;
     if(donor<0)donor=n;if(donor==n)hits.push_back(v);
   }
   if(donor<0){wavePeak=depth;return gain>0;}
   vector<pair<int,Ptr>> options;int start=w.rnd(3);if(!landings && w.rnd(3))corridorOptions(donor,hits,options,gain);
   for(int j=0;j<4;j++){
     if(--waveBudget<0)break;
     int axis=(start+j)%3;int toll=j==3?3000000:5+w.rnd(65);
     auto t=elastic(donor,axis,hits,toll,2+w.rnd(10));if(!t)continue;
     ++waveBoards;
     int d=t->score-a.trees[donor]->score;if(d>=gain+12)continue;
     int key=d,count=0;
     for(auto [v,p]:t->edges){
       int n=a.owner[v];
       if(n>=0 && n!=donor && wMoved[n]!=waveGen){key+=2;++count;}
     }
     if(!count && d<gain){options.insert(options.begin(),{key,t});break;}
     if(none_of(options.begin(),options.end(),[&](auto &o){return o.second->score==t->score && o.first==key;}))
       options.emplace_back(key,t);
   }
   sort(options.begin(),options.end(),[](auto &l,auto &r){return l.first<r.first;});
   for(auto &entry:options){
     auto &t=entry.second;int delta=a.trees[donor]->score-t->score;
     waveBids.push_back({donor,a.trees[donor],t});wavePlace(waveBids.back(),true);
     waveArea+=t->edges.size();++waveShifts;
     if(closeWave(gain+delta,depth+1))return true;
     waveArea-=t->edges.size();wavePlace(waveBids.back(),false);waveBids.pop_back();
   }
   return false;
 }

bool DirectedPush::relaxHoles(int before,const vector<Ptr> &original){
   ++springTries;struct Contact{int n,v,priority;};
   vector<Contact> hot;
   for(auto &b:waveBids){
     int best=-1,pivot=b.next->edges.front().first;
     for(auto [v,p]:b.oldTree->edges)if(a.owner[v]<0){
       for(int nb:adj[v]){
         if(nb<0 || a.owner[nb]<0)continue;
         int n=a.owner[nb];int val=w.rnd(20)+4*(ld[pz[nb]]-ld[pz[v]])+min(20,a.load[nb]);
         hot.push_back({n,nb,val});
         if(n==b.n && val>best){best=val;pivot=nb;}
       }
     }
     hot.push_back({b.n,pivot,25+w.rnd(12)});
   }
   sort(hot.begin(),hot.end(),[](auto l,auto r){return l.priority>r.priority;});
   ++waveGen;vector<int> visited;int budget=40;
   for(auto contact:hot){
     if(find(visited.begin(),visited.end(),contact.n)!=visited.end())continue;
     visited.push_back(contact.n);int n=contact.n,first=w.rnd(3);
     for(int j=0;j<4;j++){
       if(--budget<0)break;
       int dir=(first+j)%3;auto t=elastic(n,dir,{contact.v},3000000,4+w.rnd(10));
       if(!t || t->score>=a.trees[n]->score)continue;
       ++springWork;a.remove(n);a.put(n,t);refresh();
       if(a.score<before){++springWins;springGain+=before-a.score;return true;}
     }
     if(budget<=0)break;
   }
   vector<int> changed;
   for(int n=0;n<N;n++)if(a.trees[n]!=original[n]){changed.push_back(n);a.remove(n);}
   for(int n:changed)a.put(n,original[n]);
   refresh();return false;
 }

bool DirectedPush::wave(Bid const &bid){
   if(!bid.next || bid.next->score>=bid.oldTree->score)return false;
   ++waveGen;++waveCalls;waveBids.clear();waveBids.push_back(bid);wavePlace(bid,true);waveArea=0;waveBudget=42;
   int before=a.score,debt=config.SPRING?w.rnd(18):0;
   if(!closeWave(debt+bid.oldTree->score-bid.next->score,0))return false;
   ++bidEpoch;
   for(auto &b:waveBids){
     for(auto [v,p]:b.next->edges){
       if(v<0 || v>=V || bidTag[v]==bidEpoch ||
          (a.owner[v]>=0 && wMoved[a.owner[v]]!=waveGen) ||
          (pin[v]>=0 && pin[v]!=b.n))return false;
       if(p<0){if(v!=nets[b.n].root)return false;bidDepth[v]=0;}
       else{
         if(bidTag[p]!=bidEpoch || bidParent[p]!=b.n || find(adj[v].begin(),adj[v].end(),p)==adj[v].end())return false;
         bidDepth[v]=bidDepth[p]+delay(v,p);
       }
       bidTag[v]=bidEpoch;bidParent[v]=b.n;
     }
     int score=0;for(int t:nets[b.n].sink){
       if(bidTag[t]!=bidEpoch || bidParent[t]!=b.n)return false;
       score+=bidDepth[t];
     }
     if(score!=b.next->score)return false;
   }
   vector<Ptr> orig;
   int netGain=0;for(auto &b:waveBids)netGain+=b.oldTree->score-b.next->score;
   if(netGain<=0)orig=a.trees;
   for(auto &b:waveBids)a.remove(b.n);
   for(auto &b:waveBids)a.put(b.n,b.next);
   refresh();
   if(!orig.empty() && !relaxHoles(before,orig))return false;
   peakAcceptedWidth=max(peakAcceptedWidth,int(waveBids.size())-1);peakAcceptedDepth=max(peakAcceptedDepth,wavePeak);
   ++waveFits;++stats.wins;
   if(waveBids.size()>1){
     ++stats.acceptedBundles;stats.acceptedWidth+=waveBids.size()-1;stats.acceptedDepth+=wavePeak;
   }
   return true;
 }

} // namespace routing
