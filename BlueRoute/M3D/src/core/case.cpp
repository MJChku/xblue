// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/core/case.hpp"
#include "routing/core/json.hpp"

namespace routing {

Case readCase(istream& file) {
  Case instance;
  stringstream buffer; buffer << file.rdbuf(); string raw=buffer.str();
  P parser{raw.c_str()};J obj=parser.v();auto &grid=obj["grid"];
  instance.name = obj["name"].s;
  instance.width = grid["width"].n;
  instance.height = grid["height"].n;
  instance.layers = grid["layers"].n;
  instance.planeSize = instance.width * instance.height;
  instance.vertexCount = instance.planeSize * instance.layers;
  for (const auto& d : obj["delay"]["layer_delay"].a) instance.layerDelay.push_back(d.n);
  instance.viaDelay = obj["delay"]["via_delay"].n;
  vector<int> vertices;
  for (const auto& pin : obj["pins"].a) {
      int id = pin["id"].n;
      if (id >= int(vertices.size())) vertices.resize(id+1);
      vertices[id] = pin["x"].n + instance.width*pin["y"].n + instance.planeSize*pin["z"].n;
  }
  for (const auto& net : obj["nets"].a) {
      Net tree{vertices[net["driver"].n], {}};
      for (const auto& sink : net["sinks"].a) tree.sink.push_back(vertices[sink.n]);
      instance.nets.push_back(std::move(tree));
  }
  instance.netCount = instance.nets.size();
  const int size = instance.vertexCount, width = instance.width, plane = instance.planeSize;
  instance.pinOwner.assign(size,-1);
  instance.shaftOwner.assign(size,-1);
  instance.sinkOwner.assign(size,-1);
  instance.x.resize(size); instance.y.resize(size); instance.z.resize(size);
  instance.neighbors.resize(size);
  for (int v=0; v<size; ++v) {
      int x=instance.x[v]=v%width, y=instance.y[v]=(v/width)%instance.height;
      int z=instance.z[v]=v/plane;
      instance.neighbors[v] = {x?v-1:-1, x+1<width?v+1:-1, y?v-width:-1,
          y+1<instance.height?v+width:-1, z?v-plane:-1, z+1<instance.layers?v+plane:-1};
  }
  for (int n=0; n<instance.netCount; ++n) {
      auto pins = instance.nets[n].sink;
      for (int t : pins) instance.sinkOwner[t]=n;
      pins.push_back(instance.nets[n].root);
      for (int t : pins) {
          instance.pinOwner[t]=n;
          if (instance.layers>2) instance.shaftOwner[t+(instance.z[t]==0?plane:-plane)]=n;
      }
  }
  return instance;
}

} // namespace routing
