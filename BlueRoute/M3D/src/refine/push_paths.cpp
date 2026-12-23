// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/construct/planning.hpp"
#include "routing/core/geometry.hpp"
#include "routing/refine/push.hpp"
#include "routing/schedule/clock.hpp"

namespace routing {

bool DirectedPush::layerPlan(int &gain){
   if(L>32)return false;
   ++spineEpoch;backbone.clear();addXY(loV%WH);
   int mode=w.rnd(8);
   if(mode<4 && old.front()==loV){for(int v:old)addXY(v%WH);}
   else{
     int x=px[loV],y=py[loV],ex=px[hiV],ey=py[hiV];
     int along=w.rnd(2);
     if(mode<6){
       if(along)lineXY(ex+W*y);else lineXY(x+W*ey);
     }else if(along){
       int m=x+(ex>x?1:-1)*w.rnd(1+abs(ex-x));lineXY(m+W*y);lineXY(m+W*ey);
     }else{
       int m=y+(ey>y?1:-1)*w.rnd(1+abs(ey-y));lineXY(x+W*m);lineXY(ex+W*m);
     }
     lineXY(hiV%WH);
   }
   if(backbone.empty())return false;
   for(size_t i=1;i+1<old.size();i++)dropMark[old[i]]=epoch;
   constexpr int inf=10000000;
   int dist[32],fee[32];fill(dist,dist+L,inf);
   dist[pz[loV]]=0;rate=w.rnd(2)?3+w.rnd(40):35+w.rnd(120);
   origin.resize(backbone.size()*L);
   for(size_t i=0;i<backbone.size();i++){
     int cell=backbone[i];
     for(int z=0;z<L;z++){
       int v=cell+z*WH,o=a.owner[v];
       fee[z]=(v==loV || v==hiV || (o==seed && dropMark[v]==epoch))?0:
          (pin[v]>=0 || o==seed)?inf:o<0?0:rate*(1+min(3,a.load[v]-1))+(a.child[v]>1?32:0);
       if(i)dist[z]=min(inf,dist[z]+ld[z]*8+fee[z]);
       origin[i*L+z]=z;
     }
     auto update=[&](int z,int p){
       int cost=dist[p]+via*8+fee[z];
       if(cost<dist[z]){dist[z]=cost;origin[i*L+z]=origin[i*L+p];}
     };
     for(int z=1;z<L;z++)update(z,z-1);
     for(int z=L-2;z>=0;z--)update(z,z+1);
   }
   int z=pz[hiV];if(dist[z]>=inf)return false;
   route.clear();
   for(int i=int(backbone.size())-1;i>=0;i--){
     route.push_back(backbone[i]+z*WH);
     int tail=origin[i*L+z];while(z!=tail){z+=z<tail?1:-1;route.push_back(backbone[i]+z*WH);}
   }
   reverse(route.begin(),route.end());
   int cost=0;for(size_t i=1;i<route.size();i++)cost+=delay(route[i-1],route[i]);
   gain=a.load[hiV]*(a.depth[hiV]-a.depth[loV]-cost);return gain>0;
 }

 // Translate a connected set of perpendicular edges on one tree. All
 // additional wire in the way is moved by the same interval propagation.
bool DirectedPush::pull(){
   ++epoch;requestPorts.clear();requestLevels.clear();route.clear();
   int n=choose();seed=-1;
   axis=w.rnd(100)<52?2:w.rnd(2);ax=&axes[axis];
   auto &c=ax->netPorts[n];if(c.empty())return false;
   int id=c[w.rnd(c.size())],t=ax->port[id].old;
   sign=w.rnd(2)?1:-1;
   if(axis==2 && w.rnd(5))sign=t<L/2?1:-1;
   int level0=signedPos(t),delta=w.rnd(3)?1:2+w.rnd(axis==2?2:6);
   int dst=min(level0+delta,ax->size-1);if(dst==level0)return false;
   int quota=1+w.rnd(w.rnd(3)?50:8),cutoff=w.rnd(3);
   auto add=[&](int e){
     if(e<0 || editTag[ax->port[e].child]==epoch || ax->port[e].old!=t)return;
     editTag[ax->port[e].child]=epoch;requestPorts.push_back(e);requestLevels.push_back(dst);
   };
   add(id);
   for(size_t j=0;j<requestPorts.size() && (int)requestPorts.size()<quota;j++){
     auto &p=ax->port[requestPorts[j]];
     for(int g:p.group){
       auto &b=ax->group[g];
       if(cutoff && b.hi>b.lo)continue;
       add(b.input);for(auto port:b.ports)add(port.first);
     }
   }
   // The port visitation marks belong only to this proposal generator.
   ++epoch;++stats.attempts;
   rigid=w.rnd(4)==0;extent=1+w.rnd(5);
   if(!solve())return false;
   ++stats.closed;
   int dep=0;for(int g:touched)dep=max(dep,level[g]);
   stats.levelSum+=dep;stats.widthSum+=netsTouched.size();
   stats.maxLevel=max(stats.maxLevel,dep);stats.maxWidth=max(stats.maxWidth,(int)netsTouched.size());
   int change=collateral();if(change<0)commit(change);
   return true;
 }

bool DirectedPush::monotone(int &gain){
   int x0=px[loV],y0=py[loV],dx=abs(px[hiV]-x0),dy=abs(py[hiV]-y0);
   int sx=px[hiV]>=x0?1:-1,sy=py[hiV]>=y0?1:-1;
   int zl[2]={w.rnd(L),w.rnd(L)};
   if(w.rnd(4)){zl[0]=min(L-1,max(0,L/2-1+int(w.rnd(3))-1));zl[1]=min(L-1,max(0,L/2+int(w.rnd(3))-1));}
   if(w.rnd(2))swap(zl[0],zl[1]);
   int unit=4,fee=w.rnd(4)?6+w.rnd(55):w.rnd(6);
   for(size_t i=1;i+1<old.size();i++)dropMark[old[i]]=epoch;
   auto occ=[&](int v){
     int n=a.owner[v];
     if(n<0 || v==loV || v==hiV || (n==seed && dropMark[v]==epoch))return 0;
     if(pin[v]>=0 || n==seed)return 200000;
     return fee*(1+min(2,a.load[v]-1));
   };
   auto shaftPrice=[&](int c,int z,int t){
     int cost=0;for(;z!=t;){z+=z<t?1:-1;cost+=via*unit+occ(c+z*WH);}return cost;
   };
   int cols=dx+1;mdist.resize(cols*(dy+1)*2);mpar.resize(mdist.size());
   for(int y=0;y<=dy;y++)for(int x=0;x<=dx;x++){
     int c=x0+sx*x+W*(y0+sy*y),i=2*(y*cols+x);
     if(!x && !y){
       for(int j=0;j<2;j++){mdist[i+j]=shaftPrice(c,pz[loV],zl[j]);mpar[i+j]=-1;}
       continue;
     }
     for(int j=0;j<2;j++){
       int pred=i-2*(j?cols:1),pc=c-(j?W*sy:sx);
       if(!(j?y:x)){mdist[i+j]=100000000;mpar[i+j]=-1;continue;}
       int straight=mdist[pred+j],turn=mdist[pred+1-j]+shaftPrice(pc,zl[1-j],zl[j]);
       bool bend=turn<straight || (turn==straight && w.rnd(3)==0);
       mdist[i+j]=(bend?turn:straight)+ld[zl[j]]*unit+occ(c+zl[j]*WH);
       mpar[i+j]=pred+(bend?1-j:j);
     }
   }
   int i=mdist.size()-2;
   int d0=mdist[i]+shaftPrice(hiV%WH,zl[0],pz[hiV]),d1=mdist[i+1]+shaftPrice(hiV%WH,zl[1],pz[hiV]);
   if(min(d0,d1)>=200000)return false;
   i+=d1<d0;
   route.clear();route.push_back(hiV);
   while(i>=0){
     int pos=i/2,c=x0+sx*(pos%cols)+W*(y0+sy*(pos/cols)),z=zl[i%2];
     walkTo(c+z*WH);int p=mpar[i];if(p>=0){int u=p/2;walkTo(x0+sx*(u%cols)+W*(y0+sy*(u/cols))+z*WH);}
     i=p;
   }
   walkTo(loV);reverse(route.begin(),route.end());int cost=0;
   for(size_t j=1;j<route.size();j++)cost+=delay(route[j-1],route[j]);
   gain=(a.depth[hiV]-a.depth[loV]-cost)*a.load[hiV];return gain>0;
 }

bool DirectedPush::fanPlan(int &gain){
   ++epoch;
   for(size_t i=1;i+1<old.size();i++)dropMark[old[i]]=epoch;
   cutTag[hiV]=epoch;
   for(auto [v,p]:a.trees[seed]->edges)if(p>=0 && cutTag[p]==epoch)cutTag[v]=epoch;
   int x=px[hiV],y=py[hiV],source=old.front();
   int sx=x==px[source]?(w.rnd(2)?1:-1):x>px[source]?1:-1;
   int sy=y==py[source]?(w.rnd(2)?1:-1):y>py[source]?1:-1;
   if(!w.rnd(10))sx=-sx;if(!w.rnd(10))sy=-sy;
   int pad=2+w.rnd(8);
   int dx=min(sx>0?x:W-1-x,abs(x-px[source])+pad);
   int dy=min(sy>0?y:H-1-y,abs(y-py[source])+pad);
   int cols=dx+1,cells=cols*(1+dy);
   int pitch=cols*L,x0=x-dx*sx,y0=y-dy*sy;
   constexpr int inf=200000000;int fee=1+w.rnd(48),unit=4;
   if(!w.rnd(4))fee=55+w.rnd(90);
   field.resize(cells*L);prevField.resize(cells*L);
   int largest=unit*a.depth[hiV];
   int vert[32];if(L>32)return false;
   for(int yy=0;yy<=dy;yy++)for(int xx=0;xx<=dx;xx++){
     int base=x0+xx*sx+W*(y0+yy*sy),i=L*(yy*cols+xx);
     for(int z=0;z<L;z++){
       int j=i+z,v=base+z*WH,n=a.owner[v];
       bool start=n==seed && dropMark[v]!=epoch && cutTag[v]!=epoch;
       int toll=0;
       if(v!=hiV && n>=0 && !(n==seed && dropMark[v]==epoch)){
         if(pin[v]>=0 || n==seed)toll=inf/2;
         else toll=fee*(min(3,a.load[v])+int(a.child[v]>1));
       }
       vert[z]=via*unit+toll;
       int p=-1,d=inf;
       if(xx){p=j-L;d=field[p];}
       if(yy && field[j-pitch]<d){p=j-pitch;d=field[p];}
       d=min(inf,d+ld[z]*unit+toll);
       if(start && a.depth[v]*unit<=d){d=a.depth[v]*unit;p=-1;}
       field[j]=d;prevField[j]=p;
     }
     for(int z=1;z<L;z++)if(field[i+z-1]+vert[z]<field[i+z]){
       field[i+z]=field[i+z-1]+vert[z];prevField[i+z]=i+z-1;
     }
     for(int z=L-2;z>=0;z--)if(field[i+z+1]+vert[z]<field[i+z]){
       field[i+z]=field[i+z+1]+vert[z];prevField[i+z]=i+z+1;
     }
   }
   int j=(cells-1)*L+pz[hiV];if(field[j]>=largest)return false;
   route.clear();int cost=0;
   for(;j>=0;j=prevField[j]){
     int c=j/L,v=x0+sx*(c%cols)+W*(y0+sy*(c/cols))+(j%L)*WH;
     if(!route.empty())cost+=delay(route.back(),v);
     route.push_back(v);
   }
   loV=route.back();reverse(route.begin(),route.end());
   gain=(a.depth[hiV]-a.depth[loV]-cost)*a.load[hiV];return gain>0;
 }

int DirectedPush::estimateForce(int v){
   if(forceMark[v]==forceVersion)return forceFee[v];forceMark[v]=forceVersion;
   int best=40;
   for(int i=0;i<3;i++){
     auto &x=axes[i];int g=x.site[v];if(g<0)continue;
     auto &b=x.group[g];int t=coord(v,i);
     for(int d:{-1,1}){
       int s=t+d;if(s<0 || s>=x.size)continue;
       int effort=0;
       auto check=[&](int id){
         int p=id<0?-1-id:x.port[id].old;
         int dist=(s-p)*d;if(dist<=0)return;
         if(id<0){effort=100;return;}
         int to=adj[x.port[id].child][2*i+(d>0)];
         effort+=min(6,dist)+(to>=0 && a.owner[to]>=0 && a.owner[to]!=b.net?3:0);
       };
       check(b.input<0?-1-coord(b.entry,i):b.input);for(auto [p,wt]:b.ports)check(p);
       best=min(best,effort);
     }
   }
   return forceFee[v]=min(best,32);
 }

bool DirectedPush::stripPath(int &gain,int forbid){
   ++epoch;++stripTries;
   for(size_t i=1;i+1<old.size();i++)dropMark[old[i]]=epoch;
   cutTag[hiV]=epoch;auto &tree=a.trees[seed];
   for(auto [v,p]:tree->edges)if(p>=0 && cutTag[p]==epoch)cutTag[v]=epoch;
   int dim=w.rnd(2),cross=1-dim,from=old.front(),target=hiV;
   int last=coord(target,dim),src=coord(from,dim),sgn=last>=src?1:-1;
   if(last==src && w.rnd(2))sgn=-1;
   int len=dim?H:W,cols=cross?H:W,step=dim?W:1,stepX=cross?W:1;
   int margin=2+w.rnd(7);
   {long pr=0;for(int v:old)pr+=ld[pz[v]]-ld[L/2];margin+=normExtra(pr);}
   int rows=1+min(sgn>0?last:len-1-last,abs(last-src)+margin);
   int begin=last-(rows-1)*sgn;
   int x0=min(coord(target,cross),coord(from,cross)),x1=max(coord(target,cross),coord(from,cross));
   for(int v:old){x0=min(x0,coord(v,cross));x1=max(x1,coord(v,cross));}
   x0=max(0,x0-margin);x1=min(cols-1,x1+margin);
   cols=x1-x0+1;int pitch=cols*L,cells=rows*cols;
   field.resize(cells*L);prevField.resize(cells*L);baseCell.resize(cells*L);
   constexpr int inf=100000000;int unit=8,fee=2+w.rnd(38),lock=w.rnd(6)==0;
   vector<int> toll(pitch),originCost(pitch);
   for(int r=0;r<rows;r++){
     int idx=r*pitch,planar=(begin+r*sgn)*step;
     for(int h=0;h<cols;h++)for(int z=0;z<L;z++){
       int k=h*L+z,j=idx+k,v=planar+(x0+h)*stepX+z*WH,m=a.owner[v];baseCell[j]=v;
       bool anchor=m==seed && cutTag[v]!=epoch && dropMark[v]!=epoch;
       originCost[k]=anchor?a.depth[v]*unit:inf;
       toll[k]=0;
       if(m>=0 && v!=target && !(m==seed && dropMark[v]==epoch)){
         if(pin[v]>=0 || m==seed || lock || m==forbid)toll[k]=inf/3;
         else toll[k]=fee*(1+estimateForce(v)+min(3,a.load[v]));
       }
       field[j]=originCost[k];prevField[j]=-1;
     }
     auto price=[&](int j,int p){
       int v=baseCell[j],u=baseCell[p],f=toll[j-idx];
       if(f<inf/3 && a.owner[v]>=0 && a.owner[v]==a.owner[u] && (a.parent[v]==u || a.parent[u]==v))f=(f+5)/6;
       return delay(v,u)*unit+f;
     };
     auto update=[&](int j,int p){
       if(originCost[j-idx]!=inf)return;
       int d=field[p]+price(j,p);if(d<field[j]){field[j]=d;prevField[j]=p;}
     };
     if(r)for(int k=0;k<pitch;k++)update(idx+k,idx+k-pitch);
     for(int orientation:{1,-1}){
       for(int j=0;j<cols;j++){
         int h=orientation==1?j:cols-1-j,k=idx+h*L;
         if(j)for(int z=0;z<L;z++)update(k+z,k+z-orientation*L);
         for(int z=1;z<L;z++)update(k+z,k+z-1);
         for(int z=L-2;z>=0;z--)update(k+z,k+z+1);
       }
     }
   }
   int j=(rows-1)*pitch+(coord(target,cross)-x0)*L+pz[target];if(field[j]>=a.depth[target]*unit)return false;
   int cost=0;route.clear();
   for(;j>=0;j=prevField[j]){
     int v=baseCell[j];if(!route.empty())cost+=delay(route.back(),v);route.push_back(v);
   }
   loV=route.back();reverse(route.begin(),route.end());
   gain=(a.depth[hiV]-a.depth[loV]-cost)*a.load[hiV];return gain>0;
 }

bool DirectedPush::proposal(int &gain){
   seed=choose();auto &tree=*a.trees[seed];
   int v=tree.edges[w.rnd(tree.edges.size())].first;
   if(!exposed[seed].empty() && w.rnd(100)<34)v=exposed[seed][w.rnd(exposed[seed].size())];
   else if(!w.rnd(5))v=nets[seed].sink[w.rnd(nets[seed].sink.size())];
   int span=2+w.rnd(10);if(w.rnd(3))span+=w.rnd(65);
   for(int i=0;i<span/2 && a.interior(v);i++)v=a.kid[v];
   old.clear();old.push_back(v);
   for(int i=0;i<span && a.parent[v]>=0;i++){
     v=a.parent[v];old.push_back(v);if(!a.interior(v))break;
   }
   if(old.size()<3)return false;
   reverse(old.begin(),old.end());loV=old.front();hiV=old.back();
   if(w.rnd(100)<stripPct && a.depth[hiV]>lower(nets[seed].root,hiV))return stripPath(gain,-1);
   if(w.rnd(100)<fans && a.depth[hiV]>lower(nets[seed].root,hiV))return fanPlan(gain);
   int prev=a.depth[hiV]-a.depth[loV],lb=lower(loV,hiV);
   if(w.rnd(3)==0){
     int best=lb+a.depth[loV]+w.rnd(15),anchor=loV;
     for(int i=0;i<20;i++){
       int v=tree.edges[w.rnd(tree.edges.size())].first;
       if(a.depth[v]>a.depth[hiV] || v==hiV)continue;
       if(find(old.begin()+1,old.end(),v)!=old.end())continue;
       int score=lower(v,hiV)+a.depth[v]+w.rnd(15);
       if(score<best){anchor=v;best=score;}
     }
     loV=anchor;prev=a.depth[hiV]-a.depth[loV];lb=lower(loV,hiV);
   }
   if(prev<=lb)return false;
   if(w.rnd(100)<18){++epoch;return monotone(gain);}
   if(w.rnd(100)<83){++epoch;return layerPlan(gain);}
   route.clear();route.push_back(loV);
   int z1=w.rnd(L),z2=w.rnd(3)?z1:w.rnd(L);
   if(!w.rnd(3))z1=pz[loV];
   if(!w.rnd(3))z2=pz[hiV];
   int x=px[loV],y=py[loV],ex=px[hiV],ey=py[hiV];
   auto xy=[&](int xx,int yy,int zz){walkTo(xx+yy*W+zz*WH);};
   int mode=w.rnd(4);
   if(mode<2){
     xy(x,y,z1);
     if(!mode){xy(ex,y,z1);xy(ex,y,z2);}
     else{xy(x,ey,z1);xy(x,ey,z2);}
     xy(ex,ey,z2);walkTo(hiV);
   }else{
     int mid=mode==2?x+w.rnd(abs(ex-x)+1)*(ex>x?1:-1):y+w.rnd(abs(ey-y)+1)*(ey>y?1:-1);
     xy(x,y,z1);
     if(mode==2){xy(mid,y,z1);xy(mid,y,z2);xy(mid,ey,z2);}
     else{xy(x,mid,z1);xy(x,mid,z2);xy(ex,mid,z2);}
     xy(ex,ey,z2);walkTo(hiV);
   }
   int cost=0;
   for(size_t i=1;i<route.size();i++)cost+=delay(route[i],route[i-1]);
   gain=(prev-cost)*a.load[hiV];return gain>0;
 }

void DirectedPush::mixed(int gain){
   partial=true;int score=a.score;long long partialPorts=0;int partialDepth=0;
   for(int stage=0;stage<24;stage++){
     focus=-1;int count=0;
     for(int v:route)if(a.owner[v]>=0 && a.owner[v]!=seed){
       if(w.rnd(++count)==0)focus=a.owner[v];
     }
     if(focus<0){
       partial=false;markRoute();netsTouched.clear();touched.clear();ports.clear();
       if(a.score-gain<score && commit(-gain)){
         if(partialPorts){
           ++stats.acceptedBundles;stats.acceptedSteps+=partialPorts;stats.acceptedWidth+=savedNets.size();stats.acceptedDepth+=partialDepth;
         }
         for(int n:savedNets)saved[n].reset();savedNets.clear();return;
       }
       break;
     }
     array<pair<int,int>,6> options;
     int first=w.rnd(6);
     for(int k=0;k<6;k++){
       int d=(first+k)%6;ax=&axes[axis=d/2];sign=(d&1)?1:-1;markRoute();
       ++stats.attempts;
       options[k]={100000000,d};if(!solve())continue;
       int cost=collateral();
       if(a.score+cost-gain<score+8)options[k].first=cost+w.rnd(3);
     }
     sort(options.begin(),options.end());
     bool shifted=false;
     for(auto [cost,d]:options){
       if(cost>=100000000)break;
       ax=&axes[axis=d/2];sign=(d&1)?1:-1;markRoute();
       ++stats.attempts;if(!solve())continue;
       if(commit(collateral())){partialPorts+=ports.size();for(int g:touched)partialDepth=max(partialDepth,level[g]);shifted=true;break;}
     }
     if(!shifted)break;
   }
   restoreMixed();partial=false;focus=-1;
 }

} // namespace routing
