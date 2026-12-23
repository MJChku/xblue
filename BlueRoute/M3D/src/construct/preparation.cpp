// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/config/config.hpp"
#include "routing/construct/planning.hpp"
#include "routing/construct/preparation.hpp"
#include "routing/core/geometry.hpp"
#include "routing/schedule/budget.hpp"
#include "routing/search/repair_wave.hpp"

namespace routing {

void prepareCase(){
  configureBudget();
  // Rectilinear MST demand, distributed across each edge's bounding box,
  // gives an instance-only prior on the value of middle-layer tracks.
  vector<array<double,2>> density(WH);
  for(auto &net:nets){
    vector<int> pins{net.root};pins.insert(pins.end(),net.sink.begin(),net.sink.end());
    int count=pins.size();vector<bool> used(count);used[0]=true;
    for(int e=1;e<count;e++){
      int u=-1,v=-1,best=10000000;
      for(int i=0;i<count;i++)if(used[i])for(int j=0;j<count;j++)if(!used[j]){
        int d=abs(px[pins[i]]-px[pins[j]])+abs(py[pins[i]]-py[pins[j]]);
        if(d<best){best=d;u=i;v=j;}
      }
      used[v]=true;int a=pins[u],b=pins[v];
      int dx=abs(px[a]-px[b]),dy=abs(py[a]-py[b]);
      for(int y=min(py[a],py[b]);y<=max(py[a],py[b]);y++)
        for(int x=min(px[a],px[b]);x<=max(px[a],px[b]);x++){
          density[y*W+x][0]+=double(dx)/((1+dx)*(1+dy));
          density[y*W+x][1]+=double(dy)/((1+dx)*(1+dy));
        }
    }
  }
  demand.resize(WH);
  for(int y=0;y<H;y++)for(int x=0;x<W;x++)for(int k=0;k<2;k++){
    double sum=0;int count=0;
    for(int j=max(0,y-3);j<=min(H-1,y+3);j++)for(int i=max(0,x-3);i<=min(W-1,x+3);i++){
      sum+=density[j*W+i][k];++count;
    }
    demand[y*W+x][k]=int(16*sum/count);
  }
  prepareRent();
  halo.assign(V,-1);
  for(int v=0;v<V;v++)if(pin[v]>=0){
    for(int k=0;k<4;k++)if(adj[v][k]>=0)halo[adj[v][k]]=pin[v];
  }
  for(auto &net:nets)plans.push_back(planNet(net));
  spatialTopology.resize(N);
  #pragma omp parallel for num_threads(min(16,max(1,config.THREADS))) schedule(static)
  for(int n=0;n<N;n++)spatialTopology[n]=spatialPlan(nets[n]);
  bound.resize(L,vector<vector<int>>(L,vector<int>(W+H)));
  for(int z=0;z<L;z++)for(int k=0;k<L;k++)for(int d=0;d<W+H;++d){
    int b=100000000;
    for(int m=0;m<L;++m)b=min(b,d*ld[m]+via*(abs(z-m)+abs(k-m)));
    bound[z][k][d]=b;
  }
  prepareSteps();
  waveGrid.init();
  repairGrid.init();
}

} // namespace routing
