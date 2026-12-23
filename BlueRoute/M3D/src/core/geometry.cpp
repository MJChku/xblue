// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/core/case.hpp"
#include "routing/core/geometry.hpp"

namespace routing {

Case routingCase;
GridTables gridTables;

void prepareRent(){
 cellRent.resize(V);gridTables.planarSpace.resize(V);
 for(int v=0;v<V;++v){
   int z=pz[v],base=(z==0 || z==L-1)?8:(z==1 || z==L-2)?5:1;
   for(int dim=0;dim<2;++dim)gridTables.planarSpace[v][dim]=3+min(7,demand[v%WH][dim]/5);
   cellRent[v]=1+base/2+min(7,(demand[v%WH][0]+demand[v%WH][1])/15);
 }
}

void DistanceAtlas::build(){
   const size_t stride=2*size_t(W)-1, plane=stride*(2*size_t(H)-1);
   if(plane*L*L>16000000)return;
   data.resize(plane*L*L);offset.resize(V);origin.resize(V);
   for(int t=0;t<L;++t)for(int z=0;z<L;++z){
     auto *row=data.data()+(size_t(t)*L+z)*plane;
     for(int y=1-H;y<H;y++)for(int x=1-W;x<W;x++)
       row[(y+H-1)*stride+x+W-1]=bound[z][t][abs(x)+abs(y)];
   }
   for(int v=0;v<V;v++){
     offset[v]=pz[v]*plane+py[v]*stride+px[v];
     origin[v]=data.data()+pz[v]*L*plane+(H-1-py[v])*stride+W-1-px[v];
   }
 }

void prepareSteps(){
 atlas.build();rotatedSteps.resize(V);
 for(int u=0;u<V;u++)for(int j=0;j<12;j++)
   rotatedSteps[u][j]={adj[u][j%6],j%6<4?ld[pz[u]]:via};
}

} // namespace routing
