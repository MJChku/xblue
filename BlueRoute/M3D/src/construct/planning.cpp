// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/config/config.hpp"
#include "routing/construct/planning.hpp"
#include "routing/core/case.hpp"
#include "routing/core/geometry.hpp"

namespace routing {

void measurePilotPressure(){
 array<double,2> excess{};
 for(int axis=0;axis<2;axis++){
   const int length=axis?H:W, tracks=axis?W:H;
   vector<int> difference(length);
   for(const auto &net:nets){
     const auto &coord=axis?py:px;
     int lo=coord[net.root],hi=lo;
     for(int v:net.sink){lo=min(lo,coord[v]);hi=max(hi,coord[v]);}
     ++difference[lo];--difference[hi];
   }
   int active=0;
   const int fastest=count(ld.begin(),ld.end(),*min_element(ld.begin(),ld.end()));
   for(int cut=0;cut+1<length;cut++){
     active+=difference[cut];
     excess[axis]+=max(0,active-fastest*tracks);
   }
   excess[axis]/=tracks;
 }
 const double strength=cutPilot?min(1.,2*min(excess[0],excess[1])):1.;
 const double response=config.CUTROOT?sqrt(strength):strength;
 pilotStrength=lround(256*response*pilotPercent/100.);
 fprintf(stderr,"pilot cut overflowX=%.5f overflowY=%.5f scale=%d/256\n",
         excess[0],excess[1],pilotStrength);
}

void prepareGeometry(){
 vector<int> cover(WH);
 for(const auto &net:nets){
   vector<int> pins=net.sink;pins.push_back(net.root);
   Envelope box{W,0,H,0,0,vector<unsigned char>(WH,255)};
   for(int v:pins){
     box.x0=min(box.x0,px[v]);box.x1=max(box.x1,px[v]);
     box.y0=min(box.y0,py[v]);box.y1=max(box.y1,py[v]);
   }
   for(int c=0;c<WH;c++){
     for(int t:pins)box.pinDistance[c]=min<int>(box.pinDistance[c],abs(px[c]-px[t])+abs(py[c]-py[t]));
     cover[c]+=(px[c]>=box.x0 && px[c]<=box.x1 && py[c]>=box.y0 && py[c]<=box.y1);
   }
   envelopes.push_back(move(box));
 }
 for(auto &b:envelopes){
   for(int y=b.y0;y<=b.y1;y++)for(int x=b.x0;x<=b.x1;x++)b.overlap+=cover[y*W+x]-1;
   b.overlap/=((b.x1-b.x0+1)*(b.y1-b.y0+1));
 }
 rim.resize(WH);
 for(int c=0;c<WH;c++)rim[c]=min({px[c],W-1-px[c],py[c],H-1-py[c]});
 turnRelief.resize(WH);
 for(int axis=0;axis<2;axis++){
   vector<int> traffic;traffic.reserve(WH);
   for(const auto &d:demand)traffic.push_back(d[axis^1]);
   nth_element(traffic.begin(),traffic.begin()+WH/2,traffic.end());
   int median=1+traffic[WH/2],width=max(1,min(W,H)/3);
   for(int c=0;c<WH;c++){
     int edge=max(0,width-rim[c]);
     turnRelief[c][axis]=min(12,16*edge*median/(width*(median+demand[c][axis^1])));
     if(coreRelief){
       int along=demand[c][axis],cross=demand[c][axis^1];
       int directional=16*max(0,along-cross)/(1+along+cross);
       turnRelief[c][axis]=max<int>(turnRelief[c][axis],min(12,directional));
     }
   }
 }
}

vector<Group> spatialPlan(const Net &net){
 int k=net.sink.size();if(k>8)return {};
 vector<int> xs{px[net.root]},ys{py[net.root]};
 for(int t:net.sink){xs.push_back(px[t]);ys.push_back(py[t]);}
 auto uniq=[](auto &v){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());};
 uniq(xs);uniq(ys);int nx=xs.size(),ny=ys.size(),plane=nx*ny,m=plane*L,full=(1<<k)-1;
 auto node=[&](int t){return int(lower_bound(xs.begin(),xs.end(),px[t])-xs.begin())+
      nx*int(lower_bound(ys.begin(),ys.end(),py[t])-ys.begin())+plane*pz[t];};
 struct Edge{int to,length,price;};
 vector<vector<Edge>> graph(m);
 auto link=[&](int i,int j,int length,int price){
   graph[i].push_back({j,length,price});graph[j].push_back({i,length,price});
 };
 for(int z=0;z<L;z++)for(int y=0;y<ny;y++)for(int x=0;x<nx;x++){
   int i=x+nx*y+plane*z,v=xs[x]+W*ys[y]+WH*z;
   if(z)link(i,i-plane,via,config.TOPVIA+cellRent[v]);
   for(int axis=0;axis<2;axis++){
     if(axis?y+1>=ny:x+1>=nx)continue;
     int steps=axis?ys[y+1]-ys[y]:xs[x+1]-xs[x],inc=axis?W:1;
     int cost=0;for(int s=1;s<=steps;s++)cost+=3+cellRent[v+inc*s];
     link(i,i+(axis?nx:1),ld[z]*steps,cost);
   }
 }
 const int inf=100000000,unit=config.TOPUNIT;
 vector<vector<int>> dp(full+1,vector<int>(m,inf)),partition(full+1,vector<int>(m));
 vector<vector<int>> origin(full+1,vector<int>(m,-1));
 using Item=pair<int,int>;
 for(int mask=1;mask<=full;mask++){
   auto &cost=dp[mask];int load=__builtin_popcount(unsigned(mask));
   if(load==1)cost[node(net.sink[__builtin_ctz(unsigned(mask))])]=0;
   else for(int a=(mask-1)&mask;a;a=(a-1)&mask){
     int b=mask^a;if(a>b)continue;
     for(int v=0;v<m;v++)if(int d=dp[a][v]+dp[b][v];d<cost[v]){
       cost[v]=d;partition[mask][v]=a;
     }
   }
   vector<Item> heap;
   for(int v=0;v<m;v++)if(cost[v]<inf){heap.emplace_back(cost[v],v);origin[mask][v]=v;}
   make_heap(heap.begin(),heap.end(),greater<Item>());
   while(!heap.empty()){
     pop_heap(heap.begin(),heap.end(),greater<Item>());auto [d,v]=heap.back();heap.pop_back();
     if(cost[v]!=d)continue;
     for(auto edge:graph[v]){
       int next=d+unit*load*edge.length+edge.price;
       if(next>=cost[edge.to])continue;
       cost[edge.to]=next;origin[mask][edge.to]=origin[mask][v];
       heap.emplace_back(next,edge.to);push_heap(heap.begin(),heap.end(),greater<Item>());
     }
   }
 }
 vector<Group> groups;
 auto trace=[&](auto &&self,int mask,int v)->int{
   if(!(mask&(mask-1)))groups.push_back({-1,-1,net.sink[__builtin_ctz(unsigned(mask))],1});
   else{
     int meet=origin[mask][v],a=partition[mask][meet];
     int left=self(self,a,meet),right=self(self,mask^a,meet);
     groups.push_back({left,right,-1,__builtin_popcount(unsigned(mask))});
   }
   return int(groups.size())-1;
 };
 trace(trace,full,node(net.root));return groups;
}

// Hanan-grid subset DP. A segment costs its length times the number of
// downstream sinks plus a wire-length term. Split locations seed shared trunks.
vector<Waypoint> planNet(const Net&net){
  int k=net.sink.size();topology.emplace_back();if(k>9)return {};
  vector<int> xs{px[net.root]},ys{py[net.root]};
  for(int t:net.sink){xs.push_back(px[t]);ys.push_back(py[t]);}
  auto uniqueSort=[](vector<int>&v){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());};
  uniqueSort(xs);uniqueSort(ys);
  vector<pair<int,int>> points;
  for(int x:xs)for(int y:ys)points.emplace_back(x,y);
  int m=points.size(),full=(1<<k)-1;
  vector<vector<int>> dp(full+1,vector<int>(m)),split=dp,dest=dp;
  auto index=[&](int v){return int(find(points.begin(),points.end(),make_pair(px[v],py[v]))-points.begin());};
  for(int mask=1;mask<=full;mask++){
    vector<int> base(m,10000000);
    if(!(mask&(mask-1)))base[index(net.sink[__builtin_ctz(mask)])]=0;
    else for(int a=(mask-1)&mask;a>0;a=(a-1)&mask){
      int b=mask^a;if(a>b)continue;
      for(int j=0;j<m;j++)if(dp[a][j]+dp[b][j]<base[j]){
        base[j]=dp[a][j]+dp[b][j];split[mask][j]=a;
      }
    }
    int wt=__builtin_popcount(mask)+3;
    for(int i=0;i<m;i++){
      dp[mask][i]=10000000;
      for(int j=0;j<m;j++){
        int c=base[j]+wt*(abs(points[i].first-points[j].first)+abs(points[i].second-points[j].second));
        if(c<dp[mask][i]){dp[mask][i]=c;dest[mask][i]=j;}
      }
    }
  }
  vector<Waypoint> wp;
  auto &groups=topology.back();
  auto trace=[&](auto&&self,int mask,int from)->int{
    if(!(mask&(mask-1))){groups.push_back({-1,-1,net.sink[__builtin_ctz(mask)],1});return groups.size()-1;}
    int j=dest[mask][from],a=split[mask][j];
    if(j!=from)wp.push_back({points[j].first,points[j].second,__builtin_popcount(mask)});
    int l=self(self,a,j),r=self(self,mask^a,j);
    groups.push_back({l,r,-1,__builtin_popcount(mask)});return groups.size()-1;
  };
  trace(trace,full,index(net.root));return wp;
}

} // namespace routing
