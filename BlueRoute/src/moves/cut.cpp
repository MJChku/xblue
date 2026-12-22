// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/moves.hpp"

namespace brx {
Patch cut(const Request &r) {
  auto a = anchor(r);
  auto s = r.view.tree(a.id).runs[a.index];
  int at = s.a + (s.b - s.a) / 2;
  auto hits = inWindow(r, {s.L, s.t, at, at}, 2, 0);
  if (hits.size() < 2 || hits.size() > 4)
    return {};
  vector<int> tracks;
  for (auto b : hits)
    tracks.push_back(r.view.tree(b.id).runs[b.index].t);
  return assignTracks(r, hits, move(tracks), false);
}
} // namespace brx
