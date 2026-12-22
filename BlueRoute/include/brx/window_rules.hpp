// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/refinement.hpp"

namespace brx {
// A worker has admitted a via through its compound bounding box while its
// parallel wire is outside the region query. low/high are actual metal in nm.
struct Exposed {
  int layer, track, low, high, inward;
};
struct Witness {
  int layer, track, along, neighbor;
  auto key() const { return tie(layer, track, along, neighbor); }
  bool operator<(const Witness &other) const { return key() < other.key(); }
};
// Construction and refinement test each interval beside an exposed pad on
// its own, a superset of DRT's corners. Final closure, which must certify the
// layout, measures corners on each owner's united metal so that it can run a
// net's wire past a pad along its own fixed pin.
inline bool unitedCorners = false;
void configureWindows(std::array<int, 2> pitches, std::array<int, 2> origins, int maxSpacingNm);
int boundarySide(int crossNm, int wireHalfNm, int viaHalfNm, bool yAxis = false);
vector<Exposed> exposedLandings(int id, const Tree &);
set<Witness> windowErrors(int id, const Tree &, const View &);
set<Witness> addedWindowErrors(int id, const Tree &, const View &);
vector<Exposed> facingPads(int l, int track, int owner, const View &);
set<Witness> physicalErrors(int id, const Tree &, const View &);
bool windowClean(const Patch &, const View &);
void addExposed(int id, Exposed);
void indexExposed(int id, const Tree &, bool add);
bool pinViewSafe(int id, int term, Cand candidate);
bool fitExtension(int id, int run, Patch &edit);
bool legalLocalEdit(int id, Patch &, bool respectReservations = true);
bool trimContacts(int id, Tree &, int run);
bool jogEnd(int id, Tree &, int run, int cut, int newAlong, int hookLayer, int hookTrack);
bool jogWitness(int id, Witness);
bool shoveEnds(int id, Witness);
bool moveFacingEnd(int id, Witness);
bool translateTrunk(int id, Tree &, int run, int track);
bool moveBridge(int id, Witness);
bool shoveForClearance(int id, Witness, bool respectReservations = true);
bool jogCut(Tree &, int cut, int layer, int crossStep, int backStep);
void moveInteriorV5s(int owner);
void lowerV5Branches();
void fitV5Ends();
vector<Via> blockedLandings(int id, const Tree &, const Patch &neighbors = {});
bool clearV5Corner(int id, Via v, size_t limit);
void shiftBlockedLandings(int id, vector<Via> blocked);
bool splitV5(int id, Via, size_t remaining);
bool bypassV5(int id, Via, size_t remaining);
bool packEndWindow(int id, Witness);
bool reconnectPair(int id, Witness);
bool reconnectEnd(int id, Witness);
bool reconnectPinAtEnd(int id, Witness);
bool shoveContact(int id, Witness);
bool reconnectV5(int id, Via contact, size_t previous);
void closeWindows();
void describeWitness(int id, Witness, const View &);
} // namespace brx
