// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/io/board_input.hpp"
#include "brx/polygon_fit.hpp"

namespace brx::io {
// A private macro via can survive even when the signal tree joins its
// lower conductor directly. Its upper plate must have area on its own.
optional<Seg> fitMacroLanding(int id, int l, int track, int along) {
  int pad = LI[l].pad, length = asap7::minLengthNm[l] * KS;
  int low, high, limit = LI[l].vert ? DIEY : DIEX;
  if (!OCC[l].reach(track, along, pad, id, pad, limit - pad, low, high))
    return {};
  int extra = max(0, length - 2 * pad);
  int left = min(along - low, extra / 2);
  int right = min(high - along, extra - left);
  left = extra - right;
  if (left > along - low)
    return {};
  static const Patch empty;
  View view{empty, empty};
  Seg landing{l, track, along - left, along + right};
  if (!fitPolygon(id, landing, view)) {
    landing = {l, track, along, along};
    if (!fitPolygon(id, landing, view))
      return {};
  }
  return landing;
}
void installMacroLanding(int id, Seg s) {
  int lo = s.a - LI[s.L].pad, hi = s.b + LI[s.L].pad;
  OCC[s.L].add(s.t, lo, hi, id);
  NETS[id].accessLandings.push_back(s);
}
void toggleLandingClaims(bool install) {
  for (int id = 0; id < int(NETS.size()); ++id)
    for (auto s : NETS[id].accessLandings) {
      int lo = s.a - LI[s.L].pad, hi = s.b + LI[s.L].pad;
      if (install)
        OCC[s.L].add(s.t, lo, hi, id);
      else
        OCC[s.L].del(s.t, lo, hi, id);
    }
}
void attachMacroLandings() {
  for (auto &n : NETS) {
    n.segs.insert(n.segs.end(), n.accessLandings.begin(), n.accessLandings.end());
    n.accessLandings.clear();
  }
}
} // namespace brx::io
