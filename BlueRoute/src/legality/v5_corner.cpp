// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/window_rules.hpp"

namespace brx {
namespace {
// A neighboring wire may already carry a committed asymmetric V5. Keep
// the end that defines the cut's legal enclosure on that same coordinate.
bool flushContacts(const Tree &tree) {
  for (auto cut : tree.cuts) {
    if (cut.k != FLUSH || cut.form == ViaForm::standard)
      continue;
    for (auto s : tree.runs) {
      if (s.L != FLUSH || s.t != cut.x || cut.y < s.a - LI[FLUSH].pad || cut.y > s.b + LI[FLUSH].pad)
        continue;
      if (cut.form == ViaForm::leftM6 && s.a - LI[FLUSH].pad != cut.y - cutHalfX[FLUSH] * KS)
        return false;
      if (cut.form == ViaForm::rightM6 && s.b + LI[FLUSH].pad != cut.y + cutHalfX[FLUSH] * KS)
        return false;
    }
  }
  return true;
}
} // namespace
bool clearV5Corner(int id, Via cut, size_t limit) {
  const int l = FLUSH;
  static const Patch empty;
  View board{empty, empty};
  int corner = rule::corner[l] * KS;
  for (int side : {-1, 1}) {
    int flush = cut.y + side * cutHalfX[FLUSH] * KS;
    for (int d : {-1, 1}) {
      int tr = trackStep(l, cut.x, d);
      for (auto iv : nearby(board, l, tr, flush - corner, flush + corner)) {
        int owner = iv.net;
        if (owner < 0 || owner == id || !iv.physical)
          continue;
        bool left = side > 0;
        int distance = left ? iv.lo - flush : flush - iv.hi;
        if (distance < 0 || distance >= corner)
          continue;
        auto &net = layouts[owner];
        for (int j = 0; j < int(net.runs.size()); ++j) {
          auto s = net.runs[j];
          if (s.L != l || s.t != tr || s.a - LI[l].pad != iv.lo || s.b + LI[l].pad != iv.hi)
            continue;
          for (int delta : {-KS, corner}) {
            Patch edit{{owner, net}};
            auto &t = edit.at(owner);
            auto &run = t.runs[j];
            if (left)
              run.a = flush + delta + LI[l].pad;
            else
              run.b = flush - delta - LI[l].pad;
            if (run.a > run.b || !legalLocalEdit(owner, edit, false) || !flushContacts(t))
              continue;
            if (blockedLandings(id, layouts[id], edit).size() >= limit)
              continue;
            publish(edit);
            return true;
          }
        }
      }
    }
  }
  return false;
}
} // namespace brx
