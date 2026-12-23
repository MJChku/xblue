// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/parallel/worker.hpp"
namespace routing {
struct OpenNeighbors;
struct VacancyMenu;

// Cost buckets carry 8x8 bitmaps. A reverse wave supplies suffix distances
// for an ordinary forward replay with the original neighbor tie order.
struct TileGeometry {
    struct Tile {int next[6],x,y,z;array<int,64> vertex;};
    vector<Tile> tiles;
    vector<int> index;
    vector<unsigned> bit;
    vector<vector<uint16_t>> simple;
    int unit=0;
    explicit TileGeometry(int threads);
};
struct TileWave {
    using Word=uint64_t;
    struct State {unsigned epoch=0;Word open=0,foreign=0,seeds=0,closed=0,toward[6]{};};
    const TileGeometry& grid;
    vector<State> state;
    vector<uint32_t> distance;
    uint32_t tag=1;
    unsigned epoch=0;
    vector<Word> pending;
    vector<vector<int>> lists;
    explicit TileWave(const TileGeometry& g):grid(g),state(g.tiles.size()),distance(V){}
    int search(Worker& w,int n,const Edges& sources,int target,int cap,const OpenNeighbors& open,
               const VacancyMenu* menu,int divisor);
    bool viable(int v,int prefix,int cap)const{
        return prefix<=cap && distance[v]-tag<=unsigned(cap-prefix);
    }
};
}
