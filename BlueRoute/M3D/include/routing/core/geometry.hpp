// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/core/tree.hpp"
#include "routing/config/config.hpp"
#include "routing/core/case.hpp"
#include "routing/core/types.hpp"

namespace routing {

extern Case routingCase;
inline const auto& W = routingCase.width;
inline const auto& H = routingCase.height;
inline const auto& L = routingCase.layers;
inline const auto& WH = routingCase.planeSize;
inline const auto& V = routingCase.vertexCount;
inline const auto& N = routingCase.netCount;
inline const auto& via = routingCase.viaDelay;
inline const auto& ld = routingCase.layerDelay;
inline const auto& px = routingCase.x;
inline const auto& py = routingCase.y;
inline const auto& pz = routingCase.z;
inline const auto& pin = routingCase.pinOwner;
inline const auto& shaft = routingCase.shaftOwner;
inline const auto& terminal = routingCase.sinkOwner;
inline const auto& adj = routingCase.neighbors;
inline const auto& nets = routingCase.nets;

// NORM: layer-normalized detour room. Each cell of detour out and back on a fast layer costs 2*ld[L/2];
// a piece on slow layers may detour until its slow-layer premium is used up.
// DEMNORM: 0 = original (demand penalty 4x stronger on fast layers); 1 = same penalty on every layer;
// 2 = penalty scaled by the layer's delay (normalized: crowding a slow layer costs more).
inline const int DEMNORM=1;

inline int demandPenalty(int dem,int pressure,int z){
  if(DEMNORM==0)return dem*pressure >> (z==2 || z==3?4:6);
  if(DEMNORM==1)return dem*pressure >> 5;
  return (dem*pressure*ld[z]/ld[L/2]) >> 6;
}

inline int normExtra(long premium){
  if(!config.NORM)return 0;
  return (int)min<long>(config.NORMCAP,premium/(2*ld[L/2]));
}

// The input pins determine the price once. A tree pays once per new cell,
// irrespective of the number of sinks downstream of a shared stem.

void prepareRent();

struct Waypoint {int x,y,weight;};

struct Group{int a,b,tip,k;};

// Address a translated copy of the existing bound table. Distinct layers retain
// their own rows, so translating a target never assumes vertical symmetry.
struct DistanceAtlas {
 vector<int> data, offset;
 vector<const int*> origin;
 void build();
};

// Address a translated copy of the existing bound table. Distinct layers retain
// their own rows, so translating a target never assumes vertical symmetry.

struct GridStep {int to,cost;};

void prepareSteps();

struct GridTables {
    vector<array<int,2>> demand;
    vector<int> halo;
    vector<int> cellRent;
    vector<array<unsigned char,2>> planarSpace;
    vector<vector<Waypoint>> plans;
    vector<vector<Group>> topology;
    vector<vector<vector<int>>> bound;
    DistanceAtlas atlas;
    vector<array<GridStep,12>> rotatedSteps;
};
extern GridTables gridTables;
inline auto& demand = gridTables.demand;
inline auto& halo = gridTables.halo;
inline auto& cellRent = gridTables.cellRent;
inline auto& plans = gridTables.plans;
inline auto& topology = gridTables.topology;
inline auto& bound = gridTables.bound;
inline auto& atlas = gridTables.atlas;
inline auto& rotatedSteps = gridTables.rotatedSteps;

inline int lower(int a,int b){if(true && !atlas.origin.empty())return atlas.origin[b][atlas.offset[a]];return bound[pz[a]][pz[b]][abs(px[a]-px[b])+abs(py[a]-py[b])];}

inline int delay(int a,int b){return routingCase.edgeDelay(a,b);}

inline int spaceCost(int u,int v){
 if(pz[u]!=pz[v])return 6;
 int dim=(py[u]!=py[v]);
 return gridTables.planarSpace[v][dim];
}

} // namespace routing
