// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/window_rules.hpp"

namespace brx {
namespace {
// The V6 lower pad extends 27 nm on M6. A V6 only 4 or 12 nm from
// the limiting V5 can cover its intended flush side even at a branch end.
bool canFlush(const Tree &tree, Via v) {
  for (auto s : tree.runs) {
    if (s.L != FLUSH || s.t != v.x || !contains(s, v.y))
      continue;
    bool left = true, right = true;
    for (Via c : tree.cuts) {
      if ((c.k != FLUSH && c.k != FLUSH + 1) || c.x != s.t || !contains(s, c.y) || key(c) == key(v))
        continue;
      if (c.k == FLUSH)
        return false;
      int half = (c.k == FLUSH + 1 ? rule::lowerPad[FLUSH + 1] : rule::upperPad[FLUSH]) * KS;
      left &= c.y - half >= v.y - cutHalfX[FLUSH] * KS;
      right &= c.y + half <= v.y + cutHalfX[FLUSH] * KS;
    }
    return left || right;
  }
  return false;
}
bool separatePads(int id, const Tree &tree, Via cut) {
  for (auto other : tree.cuts) {
    if (other.k != FLUSH + 1 || other.x != cut.x || abs(other.y - cut.y) >= rule::lowerPad[FLUSH + 1] * KS)
      continue;
    for (size_t j = 0; j < tree.runs.size(); ++j) {
      Seg s = tree.runs[j];
      if (s.L != FLUSH + 1 || s.t != other.y || !contains(s, other.x))
        continue;
      for (int d = 1; d <= 8; ++d)
        for (int side : {-1, 1}) {
          Patch edit{{id, tree}};
          auto &t = edit.at(id);
          if (translateTrunk(id, t, j, trackStep(FLUSH + 1, s.t, d * side)) && canFlush(t, cut) &&
              legalLocalEdit(id, edit, false)) {
            publish(edit);
            return true;
          }
        }
    }
  }
  return false;
}
// An interior V5 cannot meet the endpoint enclosure on either side. Bring
// its M5 trunk to a parallel M6 row and return to the original wire on M7.
bool displace(int id, const Tree &original, Via v, size_t previous = SIZE_MAX) {
  int trunk = -1;
  for (int i = 0; i < int(original.runs.size()); ++i) {
    auto s = original.runs[i];
    if (s.L == FLUSH - 1 && s.t == v.y && contains(s, v.x))
      trunk = i;
  }
  auto originalRun = find_if(original.runs.begin(), original.runs.end(),
                             [&](Seg s) { return s.L == FLUSH && s.t == v.x && contains(s, v.y); });
  if (trunk < 0 || originalRun == original.runs.end())
    return false;
  for (int dy : {-2, 2, -3, 3, -4, 4, -5, 5, -6, 6}) {
    int newRow = trackStep(FLUSH, v.x, dy);
    if (!onTrack(FLUSH, newRow))
      continue;
    for (int dx : {0, -1, 1, -2, 2, -3, 3, -4, 4}) {
      int col = trackStep(FLUSH + 1, trackCeil(FLUSH + 1, v.y), dx);
      if (!onTrack(FLUSH + 1, col) || abs(col - v.y) < rule::minLength[FLUSH] * KS)
        continue;
      int a = min(col, v.y), b = max(col, v.y);
      if (!OCC[FLUSH].isFree(newRow, a - LI[FLUSH].pad, b + LI[FLUSH].pad, id))
        continue;
      Patch edit{{id, original}};
      auto &t = edit.at(id);
      auto it = find_if(t.cuts.begin(), t.cuts.end(), [&](Via q) { return key(q) == key(v); });
      if (it == t.cuts.end())
        return false;
      it->x = newRow;
      Via moved = *it;
      t.cuts.push_back({FLUSH + 1, newRow, col});
      t.cuts.push_back({FLUSH + 1, v.x, col});
      t.runs[trunk].a = min(t.runs[trunk].a, newRow);
      t.runs[trunk].b = max(t.runs[trunk].b, newRow);
      auto &returnRun = t.runs[originalRun - original.runs.begin()];
      returnRun.a = min(returnRun.a, col);
      returnRun.b = max(returnRun.b, col);
      t.runs.push_back({FLUSH, newRow, a, b});
      t.runs.push_back({FLUSH + 1, col, min(newRow, v.x), max(newRow, v.x)});
      if (legalLocalEdit(id, edit, false) && canFlush(t, moved) &&
          (previous == SIZE_MAX || blockedLandings(id, t).size() < previous)) {
        publish(edit);
        return true;
      }
    }
  }
  return false;
}
} // namespace
void moveInteriorV5s(int id) {
  int previous = NETS[id].routingTop;
  bool used = false;
  NETS[id].routingTop = MAXL;
  auto cuts = layouts[id].cuts;
  for (auto v : cuts)
    if (v.k == FLUSH && !canFlush(layouts[id], v) && !separatePads(id, layouts[id], v))
      used |= displace(id, layouts[id], v);
  if (!used)
    NETS[id].routingTop = previous;
}
// A legal end on the current row can still face a neighboring end when
// the V5 becomes flush. Try another parallel row or move its M5 approach.
void shiftBlockedLandings(int id, vector<Via> blocked) {
  const auto &tree = layouts[id];
  size_t previous = blocked.size();
  while (!blocked.empty()) {
    bool changed = false;
    for (Via v : blocked) {
      for (int j = 0; j < int(tree.runs.size()) && !changed; ++j) {
        Seg s = tree.runs[j];
        if ((s.L != FLUSH - 1 && s.L != FLUSH) || s.t != cross(s.L, v) || !contains(s, along(s.L, v)))
          continue;
        for (int offset : {-1, 1, -2, 2, -3, 3, -4, 4, -6, 6, -8, 8}) {
          Patch edit{{id, tree}};
          auto &t = edit.at(id);
          if (!translateTrunk(id, t, j, trackStep(s.L, s.t, offset)) || !legalLocalEdit(id, edit, false) ||
              blockedLandings(id, t).size() >= previous)
            continue;
          publish(edit);
          changed = true;
          break;
        }
      }
      if (!changed) {
        int top = NETS[id].routingTop;
        NETS[id].routingTop = MAXL;
        changed = clearV5Corner(id, v, previous) || displace(id, tree, v, previous) ||
                  bypassV5(id, v, previous) || splitV5(id, v, previous) || reconnectV5(id, v, previous);
        if (!changed)
          NETS[id].routingTop = top;
      }
      if (changed)
        break;
    }
    if (!changed)
      return;
    blocked = blockedLandings(id, tree);
    if (blocked.size() >= previous)
      return;
    previous = blocked.size();
  }
}
} // namespace brx
