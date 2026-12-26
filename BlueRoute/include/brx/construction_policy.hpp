// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include <array>
#include <deque>
#include <initializer_list>
#include <mutex>
#include <vector>
inline constexpr int capOverride = 12;
inline constexpr long long budget2 = 3000;
inline constexpr double lsDetF = 1.5, detF = 1.5;
inline int detAdd = 20000;
inline constexpr int pdMin = 4;
inline constexpr double pdA = 0.3;
inline int pdL[2] = {
    6000, 2000}; // PD nets: extra cost of attaching to a pin / metal2 / metal3 piece of the tree
inline int lsDetAdd =
    20000; // line-search paths longer than lsDetF*dist + lsDetAdd are only a fallback
inline constexpr int shoveDepth = 3;
inline constexpr int maxSegs = 7;
inline constexpr int probeExp = 60;
inline int finishRem = 20000;
inline constexpr int repWin = 120000;
inline constexpr int cbStep = 8, cbDepth = 1;
inline constexpr int haloMinL = 3;
inline constexpr int clkDetour = 130, clkMaxVia = 10;
inline int connMargin = 8000;
inline constexpr int lsBreak = 2;
inline int lsBreakLen = 600;
inline constexpr int lsWin = 200000; // calibration units, scaled by setWindow
inline constexpr int lsLev = 40, lsCap = 100, lsEsc = 40;
inline constexpr int probeShoveMax = 30;
inline int probeShoveLen = 8000;
inline constexpr int hopTr = 3, hopK = 8;
inline constexpr int repExp = 400, repTg = 10, repBeam = 4;
inline constexpr long long patBudget = 600, probeBudget = 20000;
inline constexpr int netMargin = 8000;
inline bool critShoveOK = false;
// Nets no shove may move: halo owners while their halos are lifted
// (LiftedHalos), whose claims are kept for their present geometry.
inline std::vector<char> frozenNets;
inline constexpr int ndrMinL = 2;
// Work done, counted per thread and summed for "[work]" lines: deterministic
// measures of a run's effort, unlike its time on a loaded host.
enum Tally { tallySearch, tallyKinds };
struct WorkTallies {
  std::mutex m;
  std::deque<std::array<long long, tallyKinds>> slots; // one per thread, never freed
  std::array<long long, tallyKinds> *add() {
    std::lock_guard<std::mutex> g(m);
    return &slots.emplace_back(std::array<long long, tallyKinds>{});
  }
  long long sum(Tally k) {
    std::lock_guard<std::mutex> g(m);
    long long s = 0;
    for (auto &a : slots)
      s += a[k];
    return s;
  }
};
inline WorkTallies workTallies;
inline long long &tally(Tally k) {
  static thread_local std::array<long long, tallyKinds> *mine = workTallies.add();
  return (*mine)[k];
}
inline thread_local long long gWork = 0, gWorkCap = 0; // search work counter / cap (deterministic budget)
inline bool overWork() {
  ++gWork;
  ++tally(tallySearch);
  return gWorkCap > 0 && gWork > gWorkCap;
}
inline constexpr int layW = 1, viaW = 2, lowPen = 0;
// Distances below (construction units) were calibrated at a layer-1 track
// pitch of pitchRef (36 nm at 1000 DBU/um); scaleLayerChoice keeps their
// pitch counts on another technology (the identity at pitchRef).
inline constexpr long long pitchRef = 288;
inline int pld1 = 6000, pld2 = 40000,
           pld3 = 160000; // plan target layer by distance: M3 / M4 / M5 / M6
inline int m2Direct = 1200;
inline int gcellSize = 8000; // global-plan gcell
// Wrong-way jogs on a layer that takes them (rule::wrongWayJogs): per
// connection leg at most jogMax jogs, each across at most jogSpan tracks.
inline bool jogEnable = true, jogMiddle = true, jogEnds = true;
inline constexpr int jogMax = 3, jogSpan = 3;
inline int clkShort = 12000, clkMid = 300000;
inline constexpr int clkVia = 4, clkLayW = 8;
// A construction distance calibrated at pitchRef, at the technology's
// layer-1 pitch (the identity at pitchRef).
inline long long pitchNow = pitchRef;
inline int DU(long long v) { return int(v * pitchNow / pitchRef); }
inline void scaleLayerChoice(long long pitch) {
  pitchNow = pitch;
  for (int *v : {&pld1, &pld2, &pld3, &m2Direct, &gcellSize, &clkShort, &clkMid, &detAdd, &pdL[0], &pdL[1],
                 &lsDetAdd, &finishRem, &connMargin, &lsBreakLen, &probeShoveLen})
    *v = DU(*v);
}
