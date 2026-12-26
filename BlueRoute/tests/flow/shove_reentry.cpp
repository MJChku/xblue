// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
// A shove whose nested push comes back to the net it is moving. Net 0's
// run s0 moves up one track onto net 1's run c, which moves up onto net
// 0's overlapping runs s1 and s2. Merging s1 and s2 there reorders net 0's
// runs under the outer shove: it then moved the wrong index while the
// occupancy and cuts moved with s0, so s0 kept its metal without an
// occupancy entry (sky130hd jpeg: a met2 short _19449_ / _19451_).
#include "../technology.hpp"
#include "brx/constructor.hpp"
#include <cassert>
#include <map>
#include <set>
#include <tuple>
using Entry = std::tuple<int, int, int, int, int>; // layer, track, lo, hi, net
// Every padded run must hold exactly one occupancy entry, and nothing else.
static bool consistent(const char *when) {
  std::multiset<Entry> want, have;
  for (int n = 0; n < int(NETS.size()); ++n)
    for (auto s : NETS[n].segs)
      want.insert({s.L, s.t, s.a - LI[s.L].pad, s.b + LI[s.L].pad, n});
  for (int l = 0; l < NL; ++l)
    for (int t : TRK[l]) {
      std::set<Entry> seen;
      for (int b = 0; b < OCC[l].nb; ++b)
        for (const Iv &iv : OCC[l].bin(trackIdx(l, t), b))
          seen.insert({l, t, iv.lo, iv.hi, iv.net});
      have.insert(seen.begin(), seen.end());
    }
  if (want == have)
    return true;
  for (auto &[l, t, lo, hi, n] : want)
    if (!have.count({l, t, lo, hi, n}))
      printf("%s: run of net %d L%d t%d %d-%d has no occupancy entry\n", when, n, l, t / KS, lo / KS, hi / KS);
  for (auto &[l, t, lo, hi, n] : have)
    if (!want.count({l, t, lo, hi, n}))
      printf("%s: occupancy entry of net %d L%d t%d %d-%d has no run\n", when, n, l, t / KS, lo / KS, hi / KS);
  return false;
}
int main() {
  loadTechnology();
  DIEX = DIEY = 1600 * KS;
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
  const int L = 1, t0 = TRK[L][10], t1 = TRK[L][11], t2 = TRK[L][12];
  Seg s0{L, t0, 200 * KS, 400 * KS}, c{L, t1, 220 * KS, 380 * KS};
  Seg s1{L, t2, 180 * KS, 300 * KS}, s2{L, t2, 280 * KS, 420 * KS};
  NETS.resize(2);
  NETS[0].name = "b";
  NETS[1].name = "c";
  // s0 last: the merge of s1 and s2 moves it to a lower index.
  NETS[0].segs.reserve(8);
  NETS[0].segs = {s1, s2, s0};
  NETS[1].segs = {c};
  for (int n : {0, 1})
    for (auto s : NETS[n].segs)
      OCC[s.L].add(s.t, s.a - LI[s.L].pad, s.b + LI[s.L].pad, n);
  assert(consistent("before"));
  static Router router;
  // One track up only, two levels of pushes: s0 -> c -> {s1, s2}.
  Router::Forbid far{L, TRK[L].back(), 0, 0};
  bool moved = router.shoveSeg(0, 2, far, 1, 1, 2);
  bool ok = consistent("after");
  // Net 0 is still being moved by the outer frame: the nested call must not
  // merge its runs, so neither push goes through and nothing moves.
  ok &= !moved && NETS[0].segs.size() == 3 && NETS[1].segs[0].t == t1;
  for (int i = 0; ok && i < 3; ++i) {
    Seg want = i == 0 ? s1 : i == 1 ? s2 : s0, got = NETS[0].segs[i];
    ok &= got.L == want.L && got.t == want.t && got.a == want.a && got.b == want.b;
  }
  if (!ok) {
    printf("FAIL: a re-entrant shove changed the runs of the net being shoved\n");
    return 1;
  }
  printf("A nested push back onto the shoved net kept its runs and occupancy\n");
}
