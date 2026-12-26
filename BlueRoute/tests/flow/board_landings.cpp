// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "../technology.hpp"
// prepareBoard replays the occupancy of every layer in parallel. A via
// whose landing reaches the next tracks also occupies them on layers k - 1
// and k (CutGrid::add). Placed from the replay of cut layer k, that wrote
// into a layer another thread was clearing and filling: entries were lost
// or came in a different order from run to run (sky130hd jpeg: refine
// diverged, one run with a met4 short). The board must match the serial
// insertion of every tree in net order, entry for entry, on every run.
#include "brx/refinement.hpp"
#include <omp.h>
#include <tuple>
using namespace brx;
using Entry = std::tuple<int, size_t, int, int, int, bool>; // layer, bin, lo, hi, net, physical
using Cell = std::tuple<int, size_t, int, int, int>;        // layer, cell, x, y, net
static void snapshot(vector<Entry> &metal, vector<Cell> &cuts) {
  metal.clear();
  cuts.clear();
  for (int l = 0; l < NL; ++l) {
    for (size_t b = 0; b < OCC[l].bins.size(); ++b)
      for (const Iv &iv : OCC[l].bins[b])
        metal.push_back({l, b, iv.lo, iv.hi, iv.net, iv.physical});
    for (size_t c = 0; c < CUT[l].cells.size(); ++c)
      for (const CutRec &r : CUT[l].cells[c])
        cuts.push_back({l, c, r.x, r.y, r.net});
  }
}
static void clearBoard() {
  for (int l = 0; l < NL; ++l) {
    OCC[l].bins.clearBuckets();
    CUT[l].clearCuts();
  }
}
int main() {
  loadTechnology();
  DIEX = DIEY = 12000 * KS;
  for (int l = 0; l < NL; ++l) {
    TIX[l].assign(DIEX + 1, -1);
    LI[l].tp = rule::pitch[l] * KS;
    for (int tr = 12 * KS; tr < DIEX; tr += LI[l].tp) {
      TIX[l][tr] = TRK[l].size();
      TRK[l].push_back(tr);
    }
    LI[l].tn = TRK[l].size();
    OCC[l].init(l, DIEX);
    CUT[l].init(l);
  }
  // Cut layer 2 joins layers 1 and 2; its landings reach a track and a half.
  const int k = 2, lo = k - 1, hi = k;
  rule::lowerReach[k] = rule::pitch[lo] * 3 / 2;
  rule::upperReach[k] = rule::pitch[hi] * 3 / 2;
  rule::landingReaches[k] = rule::anyLandingReaches = true;
  const int xl = LI[lo].vert ? lo : hi, yl = LI[lo].vert ? hi : lo;
  // Enough nets for prepareBoard's parallel path (2048 per shard).
  const int pairs = 2400;
  NETS.resize(2 * pairs);
  for (int m = 0; m < pairs; ++m) {
    int ix = 2 + (m * 7) % (int(TRK[xl].size()) - 4), iy = 2 + (m * 13) % (int(TRK[yl].size()) - 4);
    Via v{k, TRK[xl][ix], TRK[yl][iy]};
    auto &a = NETS[2 * m], &b = NETS[2 * m + 1];
    a.name = "a" + to_string(m);
    b.name = "b" + to_string(m);
    // Net a: a via between a run on each layer.
    int ax = along(lo, v), ay = along(hi, v);
    a.segs = {{lo, cross(lo, v), ax - 20 * KS, ax + 20 * KS}, {hi, cross(hi, v), ay - 20 * KS, ay + 20 * KS}};
    a.vias = {v};
    // Net b starts where a's landing on the next track starts, alternately
    // on each layer: equal-start entries keep the order of insertion.
    bool first = true;
    wideLandingTracks(k, v.x, v.y, [&](int l, int t, int low, int) {
      if (first && t != cross(l, v) && (l == lo) == (m % 2 == 0)) {
        b.segs = {{l, t, low + LI[l].pad, low + LI[l].pad + 30 * KS}};
        first = false;
      }
      return true;
    });
    if (first) {
      printf("FAIL: the test landing reaches no next track\n");
      return 1;
    }
  }
  // Serial insertion of every tree in net order.
  prepareBoard();
  vector<Tree> trees = layouts;
  clearBoard();
  for (auto &t : layouts)
    t = Tree{};
  for (int id = 0; id < int(NETS.size()); ++id)
    publish({{id, trees[id]}});
  vector<Entry> wantMetal, haveMetal;
  vector<Cell> wantCuts, haveCuts;
  snapshot(wantMetal, wantCuts);
  omp_set_num_threads(8);
  for (int run = 0; run < 40; ++run) {
    layouts.assign(NETS.size(), Tree{});
    prepareBoard();
    snapshot(haveMetal, haveCuts);
    if (haveMetal != wantMetal || haveCuts != wantCuts) {
      printf("FAIL: run %d: the parallel board (%zu metal, %zu cuts) differs from serial insertion (%zu, %zu)\n", run,
             haveMetal.size(), haveCuts.size(), wantMetal.size(), wantCuts.size());
      return 1;
    }
  }
  printf("The parallel board matched serial insertion entry for entry (%zu metal, %zu cuts)\n", wantMetal.size(),
         wantCuts.size());
  return 0;
}
