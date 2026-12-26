// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/nearby.hpp"

namespace brx {
// The same intervals, per track and in the same order, as allNearby's scan
// of a tree that is not canonical (checkTree with canonical false).
TreeTracks::TreeTracks(const Patch &patch) {
  struct Entry {
    array<int, 3> key;
    Iv iv;
  };
  vector<Entry> entries;
  for (const auto &[id, t] : patch) {
    for (const auto &s : t.runs)
      entries.push_back({{id, s.L, s.t}, {s.a - LI[s.L].pad, s.b + LI[s.L].pad, id}});
    for (const Jog &j : t.jogs)
      jogTracks(j, [&](int track) {
        if (none_of(t.runs.begin(), t.runs.end(), [&](const Seg &s) { return runAt(s, j.L, track, j.a); }))
          entries.push_back({{id, j.L, track}, {j.a - LI[j.L].pad, j.a + LI[j.L].pad, id}});
      });
    for (auto c : t.cuts)
      for (int l : {c.k - 1, c.k}) {
        if (l < 0 || l > MAXL)
          continue;
        if (any_of(t.runs.begin(), t.runs.end(), [&](Seg s) { return coversLanding(s, l, c); }))
          continue;
        auto [lo, hi] = metalSpan(l, c);
        entries.push_back({{id, l, cross(l, c)}, {lo, hi, id}});
      }
  }
  // Stable: within a track, runs, then jog pads, then cut landings, each in
  // tree order.
  stable_sort(entries.begin(), entries.end(), [](const Entry &a, const Entry &b) { return a.key < b.key; });
  ivs.reserve(entries.size());
  for (size_t i = 0; i < entries.size(); ++i) {
    if (!i || entries[i].key != entries[i - 1].key)
      keys.push_back({entries[i].key, {int(i), int(i)}});
    ivs.push_back(entries[i].iv);
    keys.back().second.second = int(i) + 1;
  }
}
} // namespace brx
