// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/constructor.hpp"
#include "brx/interval_bridge.hpp"

// Open a short stair from a trapped M2 contact to a nearby M4 track.
// Each displacement uses the existing segment shove with its terminal and
// incident-via checks. The joining search still validates the final branch.
bool openBridgeEscape(int id, const vector<Anchor> &starts, const function<bool(const Anchor &)> &join) {
  Router router;
  for (const auto &s : starts) {
    if (bridgeSpent())
      return false;
    if (s.terminal < 0)
      continue;
    auto tracks = [](int l, int at) {
      vector<int> near;
      int lo = at - 4 * LI[l].tp, hi = at + 4 * LI[l].tp;
      for (int t = trackCeil(l, lo); onTrack(l, t) && t <= hi; t = trackStep(l, t, 1))
        near.push_back(t);
      stable_sort(near.begin(), near.end(), [&](int a, int b) { return abs(a - at) < abs(b - at); });
      return near;
    };
    if (s.layer > 0) {
      int l = s.layer;
      for (int next : {l - 1, l + 1}) {
        if (next < 0 || next >= NL)
          continue;
        for (int target : tracks(next, s.along)) {
          if (bridgeSpent())
            return false;
          int x = LI[l].vert ? s.track : target, y = LI[l].vert ? target : s.track;
          int half = rule::minLength[next] * KS / 2;
          if (CUT[max(l, next)].check(x, y, id) >= 0 &&
              router.clearRegion(id, l, s.track, min(target, s.along) - LI[l].pad,
                                 max(target, s.along) + LI[l].pad) &&
              router.clearRegion(id, next, target, s.track - half, s.track + half) && join(s))
            return true;
        }
      }
      continue;
    }
    for (int column : tracks(1, s.along)) {
      if (!router.clearRegion(id, 0, s.track, min(s.along, column) - LI[0].pad,
                              max(s.along, column) + LI[0].pad) ||
          CUT[1].check(s.track, column, id) < 0)
        continue;
      for (int row : tracks(2, s.track)) {
        if (bridgeSpent())
          return false;
        if (!router.clearRegion(id, 1, column, min(s.track, row) - LI[1].pad,
                                max(s.track, row) + LI[1].pad) ||
            CUT[2].check(row, column, id) < 0)
          continue;
        if (router.clearRegion(id, 2, row, column - LI[2].pad, column + LI[2].pad) && join(s))
          return true;
      }
    }
  }
  return false;
}
