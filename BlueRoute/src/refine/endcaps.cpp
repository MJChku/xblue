// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/refinement.hpp"

namespace brx {
namespace {
bool needsRepair(int id, const Tree &t) {
  static const Patch empty;
  View board{empty, empty};
  for (auto s : t.runs) {
    int pad = LI[s.L].pad, lo = s.a - pad, hi = s.b + pad;
    if (hi - lo < asap7::minLengthNm[s.L] * KS)
      return true;
    // A port or cell pin can form a separate polygon of this same net.
    for (auto f : nearby(board, s.L, s.t, lo - LI[s.L].S + 1, hi + LI[s.L].S - 1))
      if (f.net == fixedOwner(id) && (f.hi < lo || f.lo > hi))
        return true;
    int corner = asap7::cornerNm[s.L] * KS;
    for (int d : {-1, 1}) {
      int tr = trackStep(s.L, s.t, d);
      if (abs(tr - s.t) != asap7::pitchNm[s.L] * KS)
        continue;
      for (int end : {lo, hi})
        for (auto f : nearby(board, s.L, tr, end - corner, end + corner))
          if (asap7::facingEnds(lo - f.hi, s.L) || asap7::facingEnds(f.lo - hi, s.L))
            return true;
    }
  }
  return false;
}
} // namespace
void repairEndcaps() {
  long long count = 0;
  Cost delta;
  for (int id = 0; id < int(layouts.size()); ++id) {
    if (!movable(id) || !needsRepair(id, layouts[id]))
      continue;
    Patch edit{{id, layouts[id]}};
    if (!legalize({}, edit))
      continue;
    const auto &t = edit.begin()->second;
    if (t.runs.size() == layouts[id].runs.size() &&
        equal(t.runs.begin(), t.runs.end(), layouts[id].runs.begin(),
              [](Seg a, Seg b) { return key(a) == key(b); }))
      continue;
    delta = delta + (cost(layouts[id]) - cost(t));
    publish(edit);
    ++count;
  }
  cout << "endcaps " << count << " " << delta.wire << " " << delta.vias << "\n";
}
} // namespace brx
