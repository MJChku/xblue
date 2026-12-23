// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/core/types.hpp"
#include "routing/parallel/team.hpp"

namespace routing {

// Parents are complete legal layouts. Connect two net IDs when choosing
// different parents for them would cause an occupancy conflict. Each resulting
// component can inherit either parent's trees independently.
// Taking a donor tree only forces the incumbent trees whose vertices it
// uses to move. These implications are directed. Maximum-weight closure
// gives the best legal mix of the two parents without changing any wire.
 // Two legal layouts can share several fixed junctions on the same net.
 // Cut both trees at common junctions with the same downstream sinks.
 // A source piece requires every incumbent piece whose interior it occupies.
 // Maximum-weight closure chooses the exact best compatible set of pieces.
struct AnchorScratch {
   struct Side {
     vector<int> seen=vector<int>(V),parent=vector<int>(V),children=vector<int>(V);
     vector<int> nearest=vector<int>(V),load=vector<int>(V);
     vector<unsigned long long> mask=vector<unsigned long long>(V);
   } side[2];
   vector<int> anchor=vector<int>(V),tag=vector<int>(V),incoming=vector<int>(V);
   vector<int> basePiece=vector<int>(V),baseStamp=vector<int>(V);
   int epoch=0,serial=0;
 };

struct Patch {int x,y,r,fee;};

void resetWeave();

int weave(const vector<Ptr>&baseTrees,const vector<Ptr>&source,vector<Ptr>&result,const Patch *patch=nullptr);

int anchorMix(const vector<Ptr>&source);

int mixLocked(const vector<Ptr> &source);

int recombine(Worker &w,bool pull);

} // namespace routing
