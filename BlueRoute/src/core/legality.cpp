// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/polygon_fit.hpp"

namespace brx {
// A monotone, single-polygon extension leaves every terminal and cut in place.
bool fitExtension(int id, int run, Patch &edit) {
  static const Patch empty;
  auto &t = edit.at(id);
  View view{empty, edit};
  Seg before = t.runs.at(run), fitted = before;
  if (!fitPolygon(id, fitted, view) || key(before) == key(fitted))
    return false;
  // An extension can merge a same-net neighbor. Recheck the united interval.
  for (size_t j = 0; j < t.runs.size();) {
    auto s = t.runs[j];
    if (s.L != fitted.L || s.t != fitted.t || s.a - fitted.b >= 2 * LI[s.L].pad + LI[s.L].S ||
        fitted.a - s.b >= 2 * LI[s.L].pad + LI[s.L].S) {
      ++j;
      continue;
    }
    fitted.a = min(fitted.a, s.a);
    fitted.b = max(fitted.b, s.b);
    t.runs.erase(t.runs.begin() + j);
  }
  t.runs.push_back(fitted);
  if (!fitPolygon(id, t.runs.back(), view))
    return false;
  // A second expansion beyond the union needs a new joint transaction.
  if (key(fitted) != key(t.runs.back()))
    return false;
  t.runs = mergeRuns(move(t.runs));
  View old{empty, empty};
  auto prev = windowErrors(id, layouts[id], old), next = windowErrors(id, t, view);
  return includes(prev.begin(), prev.end(), next.begin(), next.end());
}
bool legalize(const Patch &base, Patch &edits, bool closure) {
  if (edits.empty())
    return false;
  View v{base, edits};
  bool covered = true;
  for (auto &[id, t] : edits) {
    if (id < 0 || id >= int(NETS.size()) || NETS[id].opens || (!closure && !movable(id)))
      return false;
    for (auto c : t.cuts) {
      if (c.k < 0 || c.k >= NL)
        return false;
      if (c.k == FLUSH && c.form != ViaForm::standard)
        covered = false;
    }
    for (auto s : t.runs)
      if (s.L < 0 || s.L >= NL || !onTrack(s.L, s.t) || s.a > s.b)
        return false;
    canonical(t);
    if (!cleanCuts(id, t, v, true))
      return false;
  }
  v.canonicalCandidates = covered;
  for (int pass = 0; pass < 8; ++pass) {
    bool changed = false;
    for (auto &[id, t] : edits) {
      bool extended = false;
      for (auto &s : t.runs) {
        Seg before = s;
        if (!fitPolygon(id, s, v))
          return false;
        extended |= key(s) != key(before);
      }
      if (extended) {
        t.runs = mergeRuns(move(t.runs));
        changed = true;
      }
    }
    if (!changed) {
      for (const auto &[id, t] : edits)
        if (!connected(id, t) || !jogPadsClear(id, t, v))
          return false;
      if (!closure)
        return windowClean(edits, v);
      static const Patch empty;
      View before{base, empty};
      for (const auto &[id, t] : edits) {
        auto after = windowErrors(id, t, v);
        if (after.empty())
          continue;
        auto existing = windowErrors(id, before.tree(id), before);
        if (!includes(existing.begin(), existing.end(), after.begin(), after.end()))
          return false;
      }
      return true;
    }
  }
  return false;
}
} // namespace brx
