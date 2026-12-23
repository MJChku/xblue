// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/core/io.hpp"
#include <cstdio>

namespace routing {

bool writeLayout(const std::string& path,const Case& instance,const Solution& layout) {
  FILE*out=fopen(path.c_str(),"w");if(!out)return false;
  fprintf(out,"{\"format\":\"m3d-submission\",\"version\":1,\"instance\":\"%s\",\"routes\":[",instance.name.c_str());
  for(int n=0;n<instance.netCount;n++){
    fprintf(out,"%s{\"net\":%d,\"edges\":[",n?",":"",n);
    bool first=true;for(auto [v,p]:layout.trees[n]->edges)if(p>=0){
      fprintf(out,"%s[[%d,%d,%d],[%d,%d,%d]]",first?"":",",instance.x[v],instance.y[v],instance.z[v],instance.x[p],instance.y[p],instance.z[p]);first=false;}
    fputs("]}",out);
  }
  fputs("]}\n",out);
  const bool written = !ferror(out);
  return fclose(out)==0 && written;
}

} // namespace routing
