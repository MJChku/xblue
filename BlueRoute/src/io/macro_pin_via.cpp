// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/io/macro_access.hpp"
#include "brx/occupancy.hpp"

namespace brx::io {
// A short fixed M4 terminal may share its inward end with a neighboring
// short pin. Keep all new M4 metal inside its aperture and descend to M3.
bool enclosedM4Access(const MacroPort &p, const Shape &s, const function<bool(const Shape &)> &freeM3) {
  if (s.x2 - s.x1 < 24 || s.y2 - s.y1 < 24)
    return false;
  int y = s.y1 + (s.y2 - s.y1) / 2;
  int left = s.x1 + 12, right = s.x2 - 12;
  vector<int> columns;
  for (int t = trackCeil(1, left * KS); onTrack(1, t) && t <= right * KS; t = trackStep(1, t, 1))
    columns.push_back(t / KS);
  columns.push_back(left + (right - left) / 2);
  for (int x : columns) {
    if (CUT[2].check(y * KS, x * KS, p.net) < 0 || !freeM3({"M3", x - 9, y - 17, x + 9, y + 17}))
      continue;
    bool direct = onTrack(1, x * KS);
    auto attach = [&](int row) {
      int lo = min(y - 17, row - 14), hi = max(y + 17, row + 14);
      int missing = max(0, asap7::minLengthNm[1] - (hi - lo));
      if (row < y)
        lo -= missing;
      else
        hi += missing;
      Shape metal{"M3", x - 9, lo, x + 9, hi};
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
      net.leads.push_back({1, x * KS, (lo + 9) * KS, (hi - 9) * KS});
      net.leadCuts.push_back({2, y * KS, x * KS, ViaForm::enclosedM4});
      CUT[2].add(y * KS, x * KS, p.net);
      if (!direct) {
        net.leadCuts.push_back({1, row * KS, x * KS});
        CUT[1].add(row * KS, x * KS, p.net);
      }
      installFixed(metal, p.net, false);
      return true;
    };
    if (direct && attach(y))
      return true;
    if (!direct)
      for (int dir : {-1, 1}) {
        int t = dir < 0 ? trackFloor(0, y * KS) : trackCeil(0, y * KS);
        for (; onTrack(0, t); t = trackStep(0, t, dir)) {
          int row = t / KS;
          if (!freeM3({"M3", x - 9, min(row, y) - 9, x + 9, max(row, y) + 9}))
            break;
          if (attach(row))
            return true;
        }
      }
  }
  return false;
}
} // namespace brx::io
