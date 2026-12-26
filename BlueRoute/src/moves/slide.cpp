// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/moves.hpp"

namespace brx {
namespace {
// Shifted copies of run i toward its preferred track, in the sequential
// search order, up to the first one the run cannot take.
template <class F> void slideOptions(const Request &r, const Tree &t, int i, F option) {
  auto s = t.runs[i];
  int target = preferredTrack(t, r.id, i);
  if (target == s.t || !onTrack(s.L, target))
    return;
  int step = target > s.t ? -1 : 1;
  for (int k = 0; k < 6 && target != s.t; ++k, target = trackStep(s.L, target, step)) {
    if (!OCC[s.L].isFree(target, s.a - LI[s.L].pad, s.b + LI[s.L].pad, r.id))
      continue;
    auto p = shiftSet(r, {{{r.id, i}, target}});
    if (p.empty() || !option(move(p)))
      return;
  }
}
// Large trees are the stragglers of a batch. Their runs are searched as
// tasks that idle threads of the team pick up; a sequential replay then
// takes exactly the choices of the serial search below. A task legalizes
// a shift only while it still beats the best price any task has seen; the
// replay legalizes whatever it needs that the tasks skipped.
Patch wideSlide(const Request &r, const Tree &t) {
  struct Option {
    long long raw;
    Patch p;
    int state = 0; // 0 not legalized, 1 legal, 2 illegal
  };
  const int n = int(t.runs.size());
  const long long start = cost(t).score();
  vector<vector<Option>> options(n);
  std::atomic<long long> bound(start);
  // Small tasks: a helper that loses its core delays the replay by little.
  constexpr int chunk = 4;
#pragma omp taskgroup
  for (int j0 = 0; j0 < n; j0 += chunk) {
#pragma omp task firstprivate(j0) shared(options, bound, r, t)
    for (int j = j0; j < min(n, j0 + chunk); ++j) {
      auto &list = options[j];
      bool settled = false;
      slideOptions(r, t, (j + r.pick) % n, [&](Patch p) {
        long long raw = cost(p.begin()->second).score();
        if (raw >= start)
          return true; // never below any replay price
        list.push_back({raw, move(p)});
        auto &o = list.back();
        if (settled || raw >= bound.load(std::memory_order_relaxed))
          return true;
        if (!legalize(r.view.base, o.p)) {
          o.state = 2;
          return true;
        }
        o.state = 1;
        settled = true;
        long long c = cost(o.p.begin()->second).score(), seen = bound.load(std::memory_order_relaxed);
        while (c < seen && !bound.compare_exchange_weak(seen, c, std::memory_order_relaxed))
          ;
        return true;
      });
    }
  }
  Patch best;
  long long price = start;
  for (auto &list : options)
    for (auto &o : list) {
      if (o.raw >= price)
        continue;
      if (!o.state)
        o.state = legalize(r.view.base, o.p) ? 1 : 2;
      if (o.state == 2)
        continue;
      long long c = cost(o.p.begin()->second).score();
      if (c < price) {
        price = c;
        best = move(o.p);
      }
      break;
    }
  return best;
}
} // namespace
Patch slide(const Request &r) {
  const auto &t = r.view.tree(r.id);
  Patch best;
  int helpers = idleExplorers.load(std::memory_order_relaxed);
  if (t.runs.size() >= 48 && helpers > 0)
    best = wideSlide(r, t);
  else {
    long long price = cost(t).score();
    for (int j = 0; j < int(t.runs.size()); ++j)
      slideOptions(r, t, (j + r.pick) % t.runs.size(), [&](Patch p) {
        if (cost(p.begin()->second).score() < price && legalize(r.view.base, p)) {
          auto c = cost(p.begin()->second).score();
          if (c < price) {
            price = c;
            best = move(p);
          }
          return false;
        }
        return true;
      });
  }
  if (!best.empty())
    markLegal();
  return best;
}
} // namespace brx
