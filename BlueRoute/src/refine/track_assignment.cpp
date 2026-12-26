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
  long long limit = before + (r.hot ? 2 * rule::viaCost : 0);
  size_t size = 0;
  for (int id : ids)
    size += r.view.tree(id).runs.size();
  // Large trees: legalize the permutations as tasks for idle threads of the
  // team, then replay the serial choice below exactly.
  struct Option {
    long long fixed, lower;
    Patch p;
    int state = 0; // 0 not legalized, 1 legal, 2 illegal
  };
  vector<Option> options;
  const int helpers = idleExplorers.load(std::memory_order_relaxed);
  const bool wide = size >= 48 && helpers > 0;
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
    if (wide) {
      if (lower < limit)
        options.push_back({fixed, lower, move(p)});
      continue;
    }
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
  if (wide) {
    auto price = [&](const Option &o) {
      long long c = o.fixed;
      for (auto &[id, t] : o.p)
        c += cost(t).score();
      return c;
    };
    std::atomic<long long> bound(limit);
    constexpr size_t chunk = 1;
#pragma omp taskgroup
    for (size_t k0 = 0; k0 < options.size(); k0 += chunk) {
#pragma omp task firstprivate(k0) shared(options, bound, r)
      for (size_t k = k0; k < min(options.size(), k0 + chunk); ++k) {
        auto &o = options[k];
        if (o.lower < bound.load(std::memory_order_relaxed)) {
          o.state = legalize(r.view.base, o.p) ? 1 : 2;
          long long c = o.state == 1 ? price(o) : LLONG_MAX, seen = bound.load(std::memory_order_relaxed);
          while (c < seen && !bound.compare_exchange_weak(seen, c, std::memory_order_relaxed))
            ;
        }
      }
    }
    for (auto &o : options) {
      if (o.lower >= limit)
        continue;
      if (!o.state)
        o.state = legalize(r.view.base, o.p) ? 1 : 2;
      if (o.state == 2)
        continue;
      long long c = price(o);
      if (c < limit) {
        limit = c;
        best = move(o.p);
      }
    }
  }
  if (!best.empty())
    markLegal();
  return best;
}
} // namespace brx
