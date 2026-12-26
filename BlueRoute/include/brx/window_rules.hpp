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
bool clearFixedFacing(int id, Witness);
bool translateTrunk(int id, Tree &, int run, int track);
bool moveBridge(int id, Witness);
bool shoveForClearance(int id, Witness, bool respectReservations = true);
bool jogCut(Tree &, int cut, int layer, int crossStep, int backStep);
void moveInteriorV5s(int owner);
void lowerV5Branches();
// Fits flush V5 landings (of the listed nets only, when given) and returns
// how many default V5s remain.
int fitV5Ends(const vector<int> *only = nullptr);
vector<Via> blockedLandings(int id, const Tree &, const Patch &neighbors = {});
// A V5 that no flush M6 end can take, as a closure witness (v5_closure.cpp).
inline constexpr int unfittedLanding = INT_MIN;
set<Witness> landingErrors(int id, const Tree &);
bool repairLanding(int id, Witness, const set<Witness> &before, bool wide, vector<int> *edited = nullptr);
vector<int> closeLandings();
// Fit again the nets closeLandings repaired and every net with a V5 still
// in the standard form.
void refitLandings(vector<int> repaired);
// Nets with a V5 still in the standard form, which the writer emits as the
// default VIA56 (a V5.M6.AUX.2 violation); and the count of such V5s.
vector<int> standardLandings();
int unfittedLandings();
bool clearV5Corner(int id, Via v, size_t limit);
void shiftBlockedLandings(int id, vector<Via> blocked);
bool splitV5(int id, Via, size_t remaining);
bool bypassV5(int id, Via, size_t remaining);
bool packEndWindow(int id, Witness);
bool reconnectPair(int id, Witness);
bool reconnectEnd(int id, Witness);
bool reconnectPinAtEnd(int id, Witness);
bool shoveContact(int id, Witness);
// Two own landings on the witness track closer than the end spacing: drop
// one cut and carry its perpendicular along its own track to another run of
// the net on the witness layer; one other net's run in the way may shift.
bool moveContactToRun(int id, Witness);
// Slide the short M2 connection of terminal u to access b, keeping its M3
// trunk (src/legality/local_closure.cpp).
bool shiftAccess(Tree &, int u, Cand b);
// Net id with tree t's runs, cuts and chosen accesses (v5_closure.cpp).
Net treeNet(int id, const Tree &t);
// Runs of t beside another net's fixed metal for less than the layer's
// minimum parallel run (v5_closure.cpp): {layer, track, fixed track, lo, hi}.
std::set<std::array<int, 5>> shortRunsBesideFixed(int id, const Tree &t);
bool reconnectV5(int id, Via contact, size_t previous);
// Local closure of the worker and geometry witnesses. Each sweep must find
// fewer witnesses than the one before, or closure stops (throwing while any
// remain). repairWitness replaces the local repair (a test seam).
void closeWindows(bool (*repairWitness)(int, Witness) = nullptr);
// Local closure's topology-keeping moves around a witness (local_closure.cpp).
bool closureMoves(int id, Witness, const std::function<bool(const Tree &, const View &)> &resolved);
void describeWitness(int id, Witness, const View &);
} // namespace brx
