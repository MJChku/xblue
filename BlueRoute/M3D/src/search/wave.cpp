// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/core/geometry.hpp"
#include "routing/search/wave.hpp"

namespace routing {

void FailureEnvelope::build(int net,const vector<int>& index){
   int root=nets[net].root,sum=0;
   for(int t:nets[net].sink)sum+=lower(root,t);
   cost.resize(V);
   for(int row=0;row<V;row+=W)for(int first=row;first<row+W;first+=32){
     int end=min(row+W,first+32),minimum=INT_MAX;
     for(int v=first;v<end;++v){
       int value=INT_MAX;
       if(pin[v]<0 || pin[v]==net){
         int cheapest=1000000000;
         for(int t:nets[net].sink)cheapest=min(cheapest,lower(v,t)-lower(root,t));
         value=sum+lower(root,v)+cheapest;
       }
       cost[v]=value;minimum=min(minimum,value);
     }
     blocks.push_back({first,end,index[first],minimum});
   }
}

void WaveGrid::init(){
   stride=W+2;plane=stride*(H+2);size=plane*(L+2);
   size_t pins=count_if(pin.begin(),pin.end(),[](int x){return x>=0;});
   if(size_t(size)*pins>32000000 || *max_element(ld.begin(),ld.end())>65535)return;
   for(auto &a:bound)for(auto &b:a)if(*max_element(b.begin(),b.end())>65535)return;
   if(size_t(N)*V<=6000000)failureEnvelopes=make_unique<FailureEnvelope[]>(N);
   step.resize(L);for(int z=0;z<L;z++)for(int j=0;j<12;j++)step[z][j]=(j%6<4)?ld[z]:via;
   layer.resize(size);
   index.resize(V);original.resize(size,-1);planar.resize(size);lowerTo.resize(V);
   int steps[6]={-1,1,-stride,stride,-plane,plane};
   for(int k=0;k<12;k++)dir[k]=steps[k%6];
   for(int v=0;v<V;v++){int p=(pz[v]+1)*plane+(py[v]+1)*stride+px[v]+1;index[v]=p;original[p]=v;layer[p]=pz[v];planar[p]=ld[pz[v]];}
   row.resize(size);first.assign(size/stride,-1);
   for(int v=0;v<V;v+=W){
     int p=index[v],r=p/stride;first[r]=v;fill_n(row.begin()+p,W,r);
   }
   for(int t=0;t<V;t++)if(pin[t]>=0){
     auto &h=lowerTo[t];h.resize(size);
     for(int v=0;v<V;v++)h[index[v]]=bound[pz[v]][pz[t]][abs(px[v]-px[t])+abs(py[v]-py[t])];
   }
 }

} // namespace routing
