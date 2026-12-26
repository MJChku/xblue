// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/io/macro_access.hpp"
#include "brx/occupancy.hpp"

namespace brx::io {
// A short fixed terminal on routing layer 2 may share its inward end with a
// neighboring short pin. Keep all new layer-2 metal inside its aperture and
// descend to layer 1 through a cut with a square upper pad.
bool enclosedM4Access(const MacroPort &p, const Shape &s, const function<bool(const Shape &)> &freeM3) {
  const int square = rule::halfWidth[2], h1 = rule::halfWidth[1], pad = rule::lowerPad[2], row1 = rule::upperPad[1];
  const string &m3 = LI[1].name;
  if (s.x2 - s.x1 < 2 * square || s.y2 - s.y1 < 2 * square)
    return false;
  // The via this access writes (ViaForm::enclosedM4, def_pin_via.cpp): a
  // wire-wide lower plate and a square upper plate. Where either plate does
  // not enclose the cut by the cut layer's ENCLOSURE rules (sky130 via2),
  // the form is not used.
  const int cx = cutHalfX[2], cy = cutHalfY[2];
  if (!rule::encloses(2, false, cx, cy, -h1, -pad, h1, pad) ||
      !rule::encloses(2, true, cx, cy, -square, -square, square, square))
    return false;
  int y = s.y1 + (s.y2 - s.y1) / 2;
  int left = s.x1 + square, right = s.x2 - square;
  vector<int> columns;
  for (int t = trackCeil(1, left * KS); onTrack(1, t) && t <= right * KS; t = trackStep(1, t, 1))
    columns.push_back(t / KS);
  columns.push_back(left + (right - left) / 2);
  for (int x : columns) {
    if (CUT[2].check(y * KS, x * KS, p.net) < 0 || !freeM3({m3, x - h1, y - pad, x + h1, y + pad}))
      continue;
    bool direct = onTrack(1, x * KS);
    auto attach = [&](int row) {
      int lo = min(y - pad, row - row1), hi = max(y + pad, row + row1);
      int missing = max(0, rule::minLength[1] - (hi - lo));
      if (row < y)
        lo -= missing;
      else
        hi += missing;
      Shape metal{m3, x - h1, lo, x + h1, hi};
      if (lo < 0 || hi > DIEX / KS || !freeM3(metal))
        return false;
      optional<Seg> landing;
      if (!direct) {
        landing = fitMacroLanding(p.net, 0, row * KS, x * KS);
        if (!landing || CUT[1].check(row * KS, x * KS, p.net) < 0)
          return false;
        installMacroLanding(p.net, *landing);
      }
      auto &net = NETS[p.net];
      auto &term = net.terms[p.terminal];
      term.macroPort = true;
      term.needsLanding = !direct;
      term.ioL = direct ? 1 : 0;
      term.iot = (direct ? x : row) * KS;
      term.ioa = (direct ? y : x) * KS;
      net.leads.push_back({1, x * KS, (lo + h1) * KS, (hi - h1) * KS});
      net.leadCuts.push_back({2, y * KS, x * KS, ViaForm::enclosedM4});
      CUT[2].add(y * KS, x * KS, p.net);
      if (!direct) {
        net.leadCuts.push_back({1, row * KS, x * KS});
        CUT[1].add(row * KS, x * KS, p.net);
      }
      installFixed(metal, p.net, false, x * KS); // off a track: as a boundary lead (connectMacroPorts)
      return true;
    };
    if (direct && attach(y))
      return true;
    if (!direct)
      for (int dir : {-1, 1}) {
        int t = dir < 0 ? trackFloor(0, y * KS) : trackCeil(0, y * KS);
        for (; onTrack(0, t); t = trackStep(0, t, dir)) {
          int row = t / KS;
          if (!freeM3({m3, x - h1, min(row, y) - h1, x + h1, max(row, y) + h1}))
            break;
          if (attach(row))
            return true;
        }
      }
  }
  return false;
}
} // namespace brx::io
