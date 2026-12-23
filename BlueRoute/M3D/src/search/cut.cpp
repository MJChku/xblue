// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/core/geometry.hpp"
#include "routing/search/cut.hpp"

namespace routing {

void initMicro(){
 if(L>6 || L<1)return;
 int sites=2*L;
 slicePaths.resize(1<<sites);
 for(int mask=1;mask<(1<<sites);mask++)for(int root=0;root<sites;root++)if(mask&(1<<root)){
   auto &t=slicePaths[mask][root];t.d.fill(30000);t.path.fill(0);
   t.d[root]=0;t.path[root]=1<<root;t.parent[root]=-1;int remaining=mask;
   while(remaining){
     int u=-1;
     for(int m=remaining;m;m&=m-1){int i=__builtin_ctz(m);if(u<0 || t.d[i]<t.d[u])u=i;}
     if(t.d[u]>=30000)break;
     remaining^=1<<u;
     for(int v:{u^1,u-2,u+2})if(v>=0 && v<sites && (remaining&(1<<v))){
       int d=t.d[u]+(v/2==u/2?ld[u/2]:via);
       if(d<t.d[v]){t.d[v]=d;t.path[v]=t.path[u]|(1<<v);t.parent[v]=u;}
     }
   }
 }
}

} // namespace routing
