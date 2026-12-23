// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/tech.hpp"

// Two tile routes can interact only inside their routing windows, including
// the surrounding spacing checks and occupancy buckets. Keep the original
// order on every shared spatial cell, and release each route as soon as its
// predecessors finish. This also permits overlap across level/color barriers.
inline int &routeWindowNesting() {
  static thread_local int nesting = 0;
  return nesting;
}
template <int shift = 13, class Bounds, class Route>
void routeWindows(int count, int threads, Bounds bounds, Route run) {
  if (count < 8 || threads == 1) {
    for (int i = 0; i < count; ++i) {
      bounds(i);
      run(i);
    }
    return;
  }

  int ny = (DIEY >> shift) + 1;
  static thread_local vector<int> last;
  last.resize(size_t((DIEX >> shift) + 1) * ny, -1);
  vector<size_t> used;
  vector<int> seen(count, -1), waiting(count), roots;
  vector<vector<int>> successors(count);
  vector<int> nextJob(count, -1), tail(count);
  iota(tail.begin(), tail.end(), 0);
  for (int i = 0; i < count; ++i) {
    auto w = bounds(i);
    int y0 = max(0, w[1]) >> shift, y1 = min(DIEY, w[3]) >> shift;
    int x0 = max(0, w[0]) >> shift, x1 = min(DIEX, w[2]) >> shift;
    if (x0 == x1 && y0 == y1) {
      int prev = last[size_t(x0) * ny + y0];
      if (prev >= 0 && successors[prev].empty()) {
        nextJob[tail[prev]] = i;
        tail[prev] = i;
        continue;
      }
    }
    for (int x = x0; x <= x1; ++x)
      for (int y = y0; y <= y1; ++y) {
        int &cell = last[size_t(x) * ny + y];
        if (cell < 0)
          used.push_back(size_t(x) * ny + y);
        if (cell >= 0 && seen[cell] != i) {
          successors[cell].push_back(i);
          seen[cell] = i;
          ++waiting[i];
        }
        cell = i;
      }
    if (!waiting[i])
      roots.push_back(i);
  }
  for (size_t cell : used)
    last[cell] = -1;
  // OpenMP may run a new task immediately on the creating thread, for
  // example when libgomp's queue is full. Each such task nests on that
  // thread's stack. Past a few levels, ready successors go to the current
  // task's worklist and run iteratively instead of becoming tasks.
  constexpr int maxNesting = 8;
  auto route = [&](auto &&self, int i) -> void {
    int &nesting = routeWindowNesting();
    ++nesting;
    vector<int> ready;
    for (;;) {
      while (i >= 0) {
        for (int j = i; j >= 0; j = nextJob[j])
          run(j);
        int next = -1;
        for (int j : successors[i]) {
          int remaining;
#pragma omp atomic capture seq_cst
          remaining = --waiting[j];
          if (remaining)
            continue;
          if (next < 0)
            next = j;
          else if (nesting < maxNesting) {
#pragma omp task firstprivate(j)
            self(self, j);
          } else
            ready.push_back(j);
        }
        i = next;
      }
      if (ready.empty())
        break;
      i = ready.back();
      ready.pop_back();
    }
    --nesting;
  };
#pragma omp parallel num_threads(min(count, threads))
#pragma omp single
  for (int i : roots) {
#pragma omp task firstprivate(i)
    route(route, i);
  }
}
