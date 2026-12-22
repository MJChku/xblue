// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
inline constexpr int MAXL = 5; // highest routing layer index used
inline constexpr int capOverride = 12;
inline constexpr long long budget2 = 3000;
inline constexpr double lsDetF = 1.5, detF = 1.5;
inline constexpr int detAdd = 20000, pdMin = 4;
inline constexpr double pdA = 0.3;
inline constexpr int pdL[2] = {
    6000, 2000}; // PD nets: extra cost of attaching to a pin / metal2 / metal3 piece of the tree
inline constexpr int lsDetAdd =
    20000; // line-search paths longer than lsDetF*dist + lsDetAdd are only a fallback
inline constexpr int shoveDepth = 3;
inline constexpr int maxSegs = 7;
inline constexpr int probeExp = 60;
inline constexpr int finishRem = 20000;
inline constexpr int repWin = 120000;
inline constexpr int cbStep = 8, cbDepth = 1;
inline constexpr int haloMinL = 3;
inline constexpr int clkDetour = 130, clkMaxVia = 10;
inline constexpr int connMargin = 8000;
inline constexpr int lsBreak = 2, lsBreakLen = 600;
inline constexpr int lsWin = 200000, lsLev = 40, lsCap = 100, lsEsc = 40;
inline constexpr int probeShoveMax = 30, probeShoveLen = 8000;
inline constexpr int hopTr = 3, hopK = 8;
inline constexpr int repExp = 400, repTg = 10, repBeam = 4;
inline constexpr long long patBudget = 600, probeBudget = 20000;
inline constexpr int netMargin = 8000;
inline bool critShoveOK = false;
inline constexpr int ndrMinL = 2;
inline thread_local long long gWork = 0, gWorkCap = 0; // search work counter / cap (deterministic budget)
inline bool overWork() {
  ++gWork;
  return gWorkCap > 0 && gWork > gWorkCap;
}
inline constexpr int layW = 1, viaW = 2, lowPen = 0;
inline constexpr int pld1 = 6000, pld2 = 40000,
                     pld3 = 160000; // plan target layer by distance: M3 / M4 / M5 / M6
inline constexpr int m2Direct = 1200;
inline constexpr int clkShort = 12000, clkMid = 300000, clkVia = 4, clkLayW = 8;
