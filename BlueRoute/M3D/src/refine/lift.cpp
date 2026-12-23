// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/config/config.hpp"
#include "routing/core/geometry.hpp"
#include "routing/refine/push.hpp"

namespace routing {

Ptr DirectedPush::fanTree(int n,int keepPct,int price){
   if(L>32)return {};
   ++retainGen;auto t=make_shared<Tree>();auto prev=a.trees[n];int root=nets[n].root;
   auto add=[&](int v,int p){
     retained[v]=retainGen;treeDist[v]=p<0?0:treeDist[p]+delay(v,p);
     t->edges.emplace_back(v,p);if(p>=0)t->space+=spaceCost(v,p);
   };
   add(root,-1);
   vector<int> queue=nets[n].sink;shuffle(queue.begin(),queue.end(),w.rng);
   if(prev && keepPct){
     for(size_t i=1;i<queue.size();i++)if(w.rnd(100)<keepPct){
       for(int v=queue[i];v>=0 && retainGenTag[v]!=retainGen;v=a.parent[v])retainGenTag[v]=retainGen;
     }
     for(auto [v,p]:prev->edges)if(p>=0 && retainGenTag[v]==retainGen)add(v,p);
   }
   int wrong=w.rnd(3),foot=1+w.rnd(8),peripheral=w.rnd(3);
   for(int target:queue){
     if(retained[target]==retainGen)continue;
     int best=100000000,unit=8,which=w.rnd(4);
     vector<int> chosen;
     int x=px[target],y=py[target];
     for(int side=0;side<4;side++){
       int d=(side+which)%4,sx=(d&1)?1:-1,sy=(d&2)?1:-1,mx=-1,my=-1;
       for(auto [v,p]:t->edges){
         int dx=(x-px[v])*sx,dy=(y-py[v])*sy;
         if(dx<0 || dy<0)continue;
         mx=max(mx,dx);my=max(my,dy);
       }
       if(mx<0)continue;
       int x0=x-mx*sx,y0=y-my*sy,cols=mx+1,cells=cols*(my+1),pitch=cols*L;
       field.resize(cells*L);prevField.resize(cells*L);int vert[32];
       constexpr int inf=160000000;
       for(int yy=0;yy<=my;yy++)for(int xx=0;xx<=mx;xx++){
         int cell=x0+xx*sx+W*(y0+yy*sy),i=L*(yy*cols+xx);
         for(int z=0;z<L;z++){
           int j=i+z,v=cell+z*WH,m=a.owner[v],toll=0;
           if(pin[v]>=0 && pin[v]!=n)toll=10000000;
           else if(m>=0 && m!=n)toll=price*(min(3,a.load[v])+int(a.child[v]>1));
           toll+=foot+peripheral*(z==L/2 || z==(L-1)/2)*min(6,demand[cell][0]/8);
           vert[z]=via*unit+toll;
           int p=-1,cost=inf;
           if(xx){p=j-L;cost=field[p]+wrong*(z%2==0);}
           if(yy && field[j-pitch]+wrong*(z%2==1)<cost){p=j-pitch;cost=field[p]+wrong*(z%2==1);}
           cost=min(inf,cost+ld[z]*unit+toll);
           if(retained[v]==retainGen){cost=unit*treeDist[v];p=-1;}
           field[j]=cost;prevField[j]=p;
         }
         for(int z=1;z<L;z++)if(retained[cell+z*WH]!=retainGen && field[i+z-1]+vert[z]<field[i+z]){
           field[i+z]=field[i+z-1]+vert[z];prevField[i+z]=i+z-1;
         }
         for(int z=L-2;z>=0;z--)if(retained[cell+z*WH]!=retainGen && field[i+z+1]+vert[z]<field[i+z]){
           field[i+z]=field[i+z+1]+vert[z];prevField[i+z]=i+z+1;
         }
       }
       int j=(cells-1)*L+pz[target];
       if(field[j]>=best || field[j]>=10000000)continue;
       best=field[j];chosen.clear();
       for(;j>=0;j=prevField[j]){
         int pos=j/L;chosen.push_back(x0+sx*(pos%cols)+W*(y0+sy*(pos/cols))+(j%L)*WH);
       }
     }
     if(chosen.empty() || retained[chosen.back()]!=retainGen)return {};
     for(int i=(int)chosen.size()-2;i>=0;i--)add(chosen[i],chosen[i+1]);
   }
   for(int u:nets[n].sink)t->score+=treeDist[u];return t;
 }

bool DirectedPush::liftProposal(int &gain){
   if(L<2)return false;
   seed=choose();
   auto &edges=a.trees[seed]->edges;
   int pivot=-1,best=-1;
   for(int j=0;j<16;j++){
     auto [v,p]=edges[w.rnd(edges.size())];if(p<0)continue;
     int premium=pz[p]==pz[v]?ld[pz[v]]-ld[L/2]:1;
     int rank=premium*(2+w.rnd(12));
     if(rank>best){best=rank;pivot=v;}
   }
   if(pivot<0 || best<=0)return false;
   int reach=4+w.rnd(30);
   liftSpan.clear();int v=a.parent[pivot];liftSpan.push_back(v);
   for(int i=0;i<reach && a.interior(v);i++){v=a.parent[v];liftSpan.push_back(v);}
   reverse(liftSpan.begin(),liftSpan.end());
   int split=liftSpan.size();v=pivot;liftSpan.push_back(v);
   for(int i=0;i<reach && a.interior(v);i++){v=a.kid[v];liftSpan.push_back(v);}
   if(liftSpan.size()<3)return false;
   ++liftEpoch;
   int x0=W,y0=H,x1=0,y1=0;
   for(int q:liftSpan){
     liftMark[q]=liftEpoch;x0=min(x0,px[q]);x1=max(x1,px[q]);y0=min(y0,py[q]);y1=max(y1,py[q]);
   }
   int pad=1+w.rnd(4);x0=max(0,x0-pad);y0=max(0,y0-pad);x1=min(W-1,x1+pad);y1=min(H-1,y1+pad);
   int low=(L-1)/2,high=L/2;if(w.rnd(4)){low=high=w.rnd(2)?low:high;}
   constexpr int inf=100000000;
   int toll=3+w.rnd(35);
   auto fee=[&](int q){
     int m=a.owner[q];if(m<0)return 0;
     if(m==seed)return liftMark[q]==liftEpoch?0:inf;
     if(pin[q]>=0)return inf;
     return toll*(1+min(3,max(0,a.load[q]-1)))+(a.child[q]>1?16:0);
   };
   auto shaftCost=[&](int q,int z){
     int c=0;
     for(;pz[q]!=z;){q+=pz[q]<z?WH:-WH;int f=fee(q);if(f>=inf)return inf;c+=via*8+f;}
     return c;
   };
   using Entry=pair<int,int>;
   priority_queue<Entry,vector<Entry>,greater<Entry>> heap;
   for(int z=low;z<=high;z++)for(int y=y0;y<=y1;y++)
     fill(liftDist.begin()+z*WH+y*W+x0,liftDist.begin()+z*WH+y*W+x1+1,inf);
   for(int i=0;i<split;i++){
     int u=liftSpan[i];
     for(int z=low;z<=high;z++){
       int q=u%WH+z*WH,d=a.depth[u]*8+shaftCost(u,z);
       if(d<liftDist[q]){liftDist[q]=d;liftPred[q]=-1;liftSource[q]=i;heap.emplace(d,q);}
     }
   }
   int ceiling=a.depth[liftSpan.back()]*8;
   while(!heap.empty()){
     auto [d,q]=heap.top();heap.pop();if(d>=ceiling)break;if(d!=liftDist[q])continue;
     for(int k=0;k<6;k++){
       int u=adj[q][k];if(u<0 || px[u]<x0 || px[u]>x1 || py[u]<y0 || py[u]>y1 || pz[u]<low || pz[u]>high)continue;
       int f=fee(u);
       if(a.owner[u]>=0 && a.owner[u]!=seed && a.owner[u]==a.owner[q] && f<inf && (a.parent[u]==q || a.parent[q]==u))f=(f+1)/2;
       int nd=d+delay(q,u)*8+f;
       if(nd<liftDist[u]){liftDist[u]=nd;liftPred[u]=q;liftSource[u]=liftSource[q];heap.emplace(nd,u);}
     }
   }
   int exit=-1,last=-1,bestKey=inf;
   for(int i=split;i<(int)liftSpan.size();i++){
     int u=liftSpan[i];
     for(int z=low;z<=high;z++){
       int q=u%WH+z*WH;if(liftDist[q]>=inf)continue;
       int key=liftDist[q]+shaftCost(u,z)-8*a.depth[u];
       if(key<bestKey){bestKey=key;last=i;exit=q;}
     }
   }
   if(exit<0 || bestKey>=0)return false;
   int left=liftSource[exit];old.assign(liftSpan.begin()+left,liftSpan.begin()+last+1);
   if(old.size()<3)return false;
   loV=old.front();hiV=old.back();
   vector<int> mid;for(int q=exit;q>=0;q=liftPred[q])mid.push_back(q);
   ++traceGen;route.clear();appendPoint(route,loV);stitch(route,mid.back(),2);
   for(auto it=mid.rbegin();it!=mid.rend();++it)appendPoint(route,*it);
   stitch(route,hiV,2);
   if(route.front()!=loV || route.back()!=hiV)return false;
   ++epoch;for(size_t i=1;i+1<old.size();i++)dropMark[old[i]]=epoch;
   int length=0;
   for(size_t i=1;i<route.size();i++){
     int q=route[i];length+=delay(q,route[i-1]);
     if(i+1<route.size() && (pin[q]>=0 || (a.owner[q]==seed && dropMark[q]!=epoch)))return false;
   }
   gain=(a.depth[hiV]-a.depth[loV]-length)*a.load[hiV];
   return gain>0;
 }

bool DirectedPush::detourPatch(int n,vector<int> const &span,int credit,int toll,int pad,vector<int>&path){
   int src=span.front(),dst=span.back(),wt=max(1,a.load[dst]);
   int oldCost=a.depth[dst]-a.depth[src],limit=4*(oldCost+(credit+6)/wt);
   int x0=W,y0=H,x1=-1,y1=-1;
   ++dogEpoch;
   for(int u:span){
     dogSpanTag[u]=dogEpoch;x0=min(x0,px[u]);x1=max(x1,px[u]);y0=min(y0,py[u]);y1=max(y1,py[u]);
   }
   if(zClaim[src]==zGen || zClaim[dst]==zGen)return false;
   x0-=pad;x1+=pad;y0-=pad;y1+=pad;
   priority_queue<pair<int,int>,vector<pair<int,int>>,greater<pair<int,int>>> open;
   dogSeen[src]=dogEpoch;dogDist[src]=0;dogParent[src]=-1;open.emplace(4*lower(src,dst),src);
   while(!open.empty()){
     auto [f,u]=open.top();open.pop();if(f>=limit)return false;
     if(u==dst){
       path.clear();for(;u>=0;u=dogParent[u])path.push_back(u);reverse(path.begin(),path.end());return true;
     }
     if(f!=dogDist[u]+4*lower(u,dst))continue;
     if(--dogQuota<=0)return false;
     for(int v:adj[u]){
       if(v<0 || px[v]<x0 || px[v]>x1 || py[v]<y0 || py[v]>y1 || zClaim[v]==zGen)continue;
       if(pin[v]>=0 && v!=dst)continue;
       int m=a.owner[v],fee=0;
       if(m==n && dogSpanTag[v]!=dogEpoch)continue;
       if(m>=0 && m!=n && zDrop[v]!=zGen){
         if(toll<0 || zBusy[m]==zGen || !a.interior(v))continue;
         fee=toll*(1+min(2,a.load[v]-1));
         if(a.owner[u]==m && (a.parent[u]==v || a.parent[v]==u))fee=(fee+2)/3;
       }
       int d=dogDist[u]+4*delay(v,u)+fee;
       if(dogSeen[v]==dogEpoch && d>=dogDist[v])continue;
       int k=d+4*lower(v,dst);if(k>=limit)continue;
       dogSeen[v]=dogEpoch;dogDist[v]=d;dogParent[v]=u;open.emplace(k,v);
     }
   }
   return false;
 }

bool DirectedPush::closeDog(int credit,int depth){
   if(credit<=0 || depth>=32 || dogQuota<=0)return false;
   int donor=-1,minV=-1,maxV=-1;
   vector<int> hits;
   for(auto &p:patches)for(size_t i=1;i+1<p.path.size();i++){
     int u=p.path[i],m=a.owner[u];if(m<0 || m==p.n || zDrop[u]==zGen)continue;
     if(zBusy[m]==zGen || !a.interior(u))return false;
     if(donor<0)donor=m;
     if(m==donor){
       hits.push_back(u);if(minV<0 || a.depth[u]<a.depth[minV])minV=u;
       if(maxV<0 || a.depth[u]>a.depth[maxV])maxV=u;
     }
   }
   if(donor<0){zDepth=depth;return true;}
   vector<int> hitspan;
   for(int v=maxV;v>=0 && a.interior(v);v=a.parent[v]){
     hitspan.push_back(v);if(v==minV)break;
   }
   if(hitspan.back()!=minV)return false;
   for(int h:hits)if(find(hitspan.begin(),hitspan.end(),h)==hitspan.end())return false;
   reverse(hitspan.begin(),hitspan.end());
   for(int attempt=0;attempt<3 && dogQuota>0;attempt++){
     vector<int> span=hitspan;
     int front=attempt==0?3+w.rnd(9):5+w.rnd(24),back=attempt==0?3+w.rnd(9):5+w.rnd(24);
     for(int j=0;j<front && a.interior(span.front());j++)span.insert(span.begin(),a.parent[span.front()]);
     for(int j=0;j<back && a.interior(span.back());j++)span.push_back(a.kid[span.back()]);
     if(span.size()>96)continue;
     vector<int> path;int toll=attempt==0?-1:2+w.rnd(13);
     if(!detourPatch(donor,span,credit,toll,2+w.rnd(5),path))continue;
     int d=0;for(size_t j=1;j<path.size();j++)d+=delay(path[j-1],path[j]);
     int remaining=credit+(a.depth[span.back()]-a.depth[span.front()]-d)*a.load[span.back()];
     if(remaining<=0)continue;
     patches.push_back({donor,move(span),move(path)});place(patches.back(),zGen);
     if(closeDog(remaining,depth+1))return true;
     place(patches.back(),0);patches.pop_back();
   }
   return false;
 }

bool DirectedPush::dogleg(int gain){
   ++zGen;patches.clear();patches.push_back({seed,old,route});place(patches[0],zGen);dogQuota=config.DOGCELLS;
   if(!closeDog(gain,0))return false;
   int before=a.score;
   for(auto &p:patches)w.save(p.n);
   for(auto &p:patches)a.remove(p.n);
   for(auto &p:patches){
     Edges e;
     for(auto [v,up]:w.original[p.n]->edges){
       if(v==p.old.back()){
         for(size_t j=1;j<p.path.size();j++)e.emplace_back(p.path[j],p.path[j-1]);
       }else if(zDrop[v]!=zGen)e.emplace_back(v,up);
     }
     w.replace(p.n,move(e));
   }
   if(a.score>=before){w.rollback();return false;}
   w.forget();refresh();return true;
 }

bool DirectedPush::graftLift(int &gain){
   if(L<2)return false;
   seed=choose();auto t=a.trees[seed];int v=-1,best=-1;
   for(int i=0;i<18;i++){
     auto [q,p]=t->edges[w.rnd(t->edges.size())];if(p<0)continue;
     int waste=pz[q]!=pz[p]?2:ld[pz[q]]-ld[L/2];
     int s=(2+w.rnd(9))*waste;
     if(s>best){best=s;v=q;}
   }
   if(v<0 || best<=0)return false;
   int walk=1+w.rnd(20);while(walk-- && a.interior(v))v=a.kid[v];
   hiV=v;old.clear();old.push_back(v);
   do{v=a.parent[v];old.push_back(v);}while(a.interior(v));
   reverse(old.begin(),old.end());if(old.size()<3)return false;
   ++liftEpoch;branchTag[hiV]=liftEpoch;
   for(auto [u,p]:t->edges)if(p>=0 && branchTag[p]==liftEpoch)branchTag[u]=liftEpoch;
   int x0=W,y0=H,x1=-1,y1=-1;
   for(int i=0;i<(int)old.size();i++){
     int q=old[i];liftMark[q]=liftEpoch;chainPos[q]=i;
     x0=min(x0,px[q]);x1=max(x1,px[q]);y0=min(y0,py[q]);y1=max(y1,py[q]);
   }
   int pad=2+w.rnd(9);x0=max(0,x0-pad);x1=min(W-1,x1+pad);y0=max(0,y0-pad);y1=min(H-1,y1+pad);
   int low=(L-1)/2,high=L/2;
   if(w.rnd(3)==0){if(w.rnd(2))low=max(0,low-1);else high=min(L-1,high+1);}
   if(w.rnd(3)==0){low=high=w.rnd(2)?(L-1)/2:L/2;}
   int fee=2+w.rnd(36),unit=8,ceiling=unit*a.depth[hiV];constexpr int inf=10000000;
   auto obstacle=[&](int u){
     if(u==hiV)return 0;
     int n=a.owner[u];if(n<0)return 0;
     if(n==seed)return liftMark[u]==liftEpoch?0:inf;
     if(pin[u]>=0)return inf;
     return fee*(1+min(2,max(0,a.load[u]-1)))+(a.child[u]>=2?26:0);
   };
   for(int z=low;z<=high;z++)for(int y=y0;y<=y1;y++)
     fill(liftDist.begin()+z*WH+y*W+x0,liftDist.begin()+z*WH+y*W+x1+1,inf);
   using Entry=pair<int,int>;priority_queue<Entry,vector<Entry>,greater<Entry>> heap;
   int target=hiV%WH;
   auto heuristic=[&](int u){return unit*(ld[L/2]*(abs(px[u]-px[hiV])+abs(py[u]-py[hiV]))+via*abs(pz[u]-pz[hiV]));};
   for(auto [u,p]:t->edges){
     if(branchTag[u]==liftEpoch || px[u]<x0 || px[u]>x1 || py[u]<y0 || py[u]>y1 || a.depth[u]>=a.depth[hiV])continue;
     for(int z=low;z<=high;z++){
       int q=u,d=a.depth[u]*unit;
       while(pz[q]!=z){q+=pz[q]<z?WH:-WH;d+=unit*via+obstacle(q);}
       int f=d+heuristic(q);
       if(f>=ceiling || d>=liftDist[q])continue;
       liftDist[q]=d;liftSource[q]=u;liftPred[q]=-1;heap.emplace(f,q);
     }
   }
   int exit=-1;
   while(!heap.empty()){
     auto [f,q]=heap.top();heap.pop();if(f>=ceiling)break;
     int d=liftDist[q];if(f!=d+heuristic(q))continue;
     if(q%WH==target){
       int to=q,score=d;while(to!=hiV){to+=pz[to]<pz[hiV]?WH:-WH;score+=unit*via+obstacle(to);}
       if(score<ceiling){ceiling=score;exit=q;}
     }
     for(int nb:adj[q]){
       if(nb<0 || px[nb]<x0 || px[nb]>x1 || py[nb]<y0 || py[nb]>y1 || pz[nb]<low || pz[nb]>high)continue;
       int toll=obstacle(nb);
       if(toll<inf && a.owner[nb]>=0 && a.owner[nb]!=seed && a.owner[nb]==a.owner[q] && (a.parent[q]==nb || a.parent[nb]==q))toll=(toll+1)/2;
       int nd=d+unit*delay(q,nb)+toll;
       if(nd>=liftDist[nb] || nd+heuristic(nb)>=ceiling)continue;
       liftDist[nb]=nd;liftPred[nb]=q;liftSource[nb]=liftSource[q];heap.emplace(nd+heuristic(nb),nb);
     }
   }
   if(exit<0)return false;
   loV=liftSource[exit];vector<int> mid;
   for(int q=exit;q>=0;q=liftPred[q])mid.push_back(q);
   ++traceGen;route.clear();appendPoint(route,loV);stitch(route,mid.back(),2);
   for(auto it=mid.rbegin();it!=mid.rend();it++)appendPoint(route,*it);
   stitch(route,hiV,2);
   if(route.front()!=loV || route.back()!=hiV || route.size()<2)return false;
   if(liftMark[loV]==liftEpoch)old.erase(old.begin(),old.begin()+chainPos[loV]);
   ++epoch;for(size_t i=1;i+1<old.size();i++)dropMark[old[i]]=epoch;
   int len=0;
   for(size_t i=1;i<route.size();i++){
     int q=route[i];len+=delay(route[i-1],q);
     if(i+1<route.size() && (pin[q]>=0 || (a.owner[q]==seed && dropMark[q]!=epoch)))return false;
   }
   gain=(a.depth[hiV]-a.depth[loV]-len)*a.load[hiV];return gain>0;
 }

void DirectedPush::layerLift(bool opening){
   ++liftStats.tries;int gain;
   if(!(w.rnd(100)<config.GRAFT?graftLift(gain):liftProposal(gain)))return;
   int before=a.score,first=w.rnd(4);
   vector<Ptr> prev;
   bool blocked=any_of(route.begin(),route.end(),[&](int v){return a.owner[v]>=0 && a.owner[v]!=seed;});
   if(blocked){++liftStats.blocked;prev=a.trees;}
   rigid=w.rnd(3)==0;extent=2+w.rnd(6);requestPorts.clear();requestLevels.clear();
   for(int j=0;j<6;j++){
     int dir=j<4?(first+j)%4:j;axis=dir/2;ax=&axes[axis];sign=(dir&1)?1:-1;markRoute();
     if(!solve())continue;
     int delta=collateral()-gain;
     if(delta<0 && commit(delta))break;
   }
   if(a.score==before && blocked){
     if(!dogleg(gain) && w.rnd(2))mixed(gain);
     if(a.score==before && w.rnd(2))zipper(gain);
     if(a.score==before && !opening && !w.rnd(3)){auto b=makeBid();if(b.next)wave(b);}
   }
   if(a.score<before){
     ++liftStats.wins;liftStats.gain+=before-a.score;
     if(blocked){
       ++liftStats.pushed;int width=-1;
       for(int n=0;n<N;n++)width+=prev[n]!=a.trees[n];
       liftStats.maxWidth=max(liftStats.maxWidth,(long long)width);
     }
   }
 }

} // namespace routing
