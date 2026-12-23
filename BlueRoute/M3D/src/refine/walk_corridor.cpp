// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/refine/walk_corridor.hpp"
#include "routing/search/repair_wave.hpp"

namespace routing {
void WalkCorridors::update(int n,const Tree& tree) {
    const auto& grid=repairGrid;
    auto& row=allowed[n];row.assign(grid.size,0);
    const int radius=max(2,int(sqrt(double(W)*H))/(8*L));
    // Project to XY before dilation so all layers remain reachable. Share
    // the padded indexing of the repair kernel, including its zero borders.
    for(auto [v,p]:tree.edges){
        int x=px[v],y=py[v];
        for(int dy=max(-y,-radius);dy<=min(H-1-y,radius);++dy){
            int lo=max(0,x-radius),hi=min(W-1,x+radius);
            int begin=grid.index[(y+dy)*W+lo];
            fill_n(row.begin()+begin,hi-lo+1,1);
        }
    }
    for(int z=1;z<L;++z)
        copy_n(row.begin()+grid.plane,grid.plane,row.begin()+(1+z)*grid.plane);
}
}
