// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/moves.hpp"

namespace brx {
RunRef anchor(const Request &r) {
  const auto &runs = r.view.tree(r.id).runs;
  int best = r.pick % runs.size();
  // Favor a long run among a rotating sample, leaving every track reachable.
  for (int j = 1; j < 4; ++j) {
    int i = (best + j * 7) % runs.size();
    if (runs[i].b - runs[i].a > runs[best].b - runs[best].a)
      best = i;
  }
  return {r.id, best};
}
vector<RunRef> inWindow(const Request &r, Rail w, int across, int reach) {
  vector<RunRef> refs;
  for (int d = -across; d <= across; ++d) {
    int tr = trackStep(w.layer, w.track, d);
    for (auto iv : nearby(r.view, w.layer, tr, w.low - reach, w.high + reach)) {
      if (!movable(iv.net))
        continue;
      const auto &runs = r.view.tree(iv.net).runs;
      for (int j = 0; j < int(runs.size()); ++j) {
        auto s = runs[j];
        if (s.L == w.layer && s.t == tr && s.a == iv.lo + LI[s.L].pad && s.b == iv.hi - LI[s.L].pad)
          refs.push_back({iv.net, j});
      }
    }
  }
  sort(refs.begin(), refs.end(), [](auto a, auto b) { return tie(a.id, a.index) < tie(b.id, b.index); });
  refs.erase(
      unique(refs.begin(), refs.end(), [](auto a, auto b) { return a.id == b.id && a.index == b.index; }),
      refs.end());
  return refs;
}
vector<RunRef> otherRuns(const Request &r, RunRef a, int radius) {
  auto s = r.view.tree(a.id).runs[a.index];
  auto hits = inWindow(r, {s.L, s.t, s.a, s.b}, radius, 0);
  hits.erase(remove_if(hits.begin(), hits.end(),
                       [&](auto b) { return b.id == a.id || r.view.tree(b.id).runs[b.index].t == s.t; }),
             hits.end());
  return hits;
}
Patch shiftSet(const Request &r, const vector<std::pair<RunRef, int>> &shifts) {
  Patch p;
  for (auto [ref, target] : shifts) {
    auto [it, fresh] = p.try_emplace(ref.id, r.view.tree(ref.id));
    if (!shiftRun(it->second, ref.id, ref.index, target))
      return {};
  }
  return p;
}
Patch exchangeTracks(const Request &r, RunRef a, RunRef b) {
  auto s = r.view.tree(a.id).runs[a.index], q = r.view.tree(b.id).runs[b.index];
  return shiftSet(r, {{a, q.t}, {b, s.t}});
}
} // namespace brx
