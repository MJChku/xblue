// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/moves.hpp"

namespace brx {
// Enumerate assignments of the selected runs to this small set of tracks.
// Each permutation keeps the perpendicular connections by stretching them.
// Score the joint geometry after fitting all polygon ends.
Patch assignTracks(const Request &r, const vector<RunRef> &runs, vector<int> tracks, bool ordered) {
  if (runs.empty() || runs.size() > 4 || tracks.size() < runs.size() || tracks.size() > 5)
    return {};
  vector<int> original;
  set<int> ids;
  long long before = 0;
  for (auto ref : runs) {
    if (!ids.insert(ref.id).second)
      return {};
    auto &t = r.view.tree(ref.id);
    original.push_back(t.runs[ref.index].t);
    before += cost(t).score();
  }
  sort(tracks.begin(), tracks.end());
  tracks.erase(unique(tracks.begin(), tracks.end()), tracks.end());
  if (tracks.size() < runs.size())
    return {};
  vector<std::pair<RunRef, int>> shifts;
  Patch best;
  long long limit = before + (r.hot ? 160 : 0);
  do {
    if (ordered && !is_sorted(tracks.begin(), tracks.begin() + runs.size()))
      continue;
    if (!is_sorted(tracks.begin() + runs.size(), tracks.end()))
      continue;
    shifts.clear();
    long long fixed = 0;
    for (size_t i = 0; i < runs.size(); ++i) {
      if (tracks[i] != original[i])
        shifts.emplace_back(runs[i], tracks[i]);
      else
        fixed += cost(r.view.tree(runs[i].id)).score();
    }
    if (shifts.empty())
      continue;
    auto p = shiftSet(r, shifts);
    if (p.empty())
      continue;
    long long lower = fixed;
    for (auto &[id, t] : p)
      lower += cost(t).score();
    if (lower >= limit || !legalize(r.view.base, p))
      continue;
    long long price = fixed;
    for (auto &[id, t] : p)
      price += cost(t).score();
    if (price < limit) {
      limit = price;
      best = move(p);
    }
  } while (next_permutation(tracks.begin(), tracks.end()));
  return best;
}
} // namespace brx
