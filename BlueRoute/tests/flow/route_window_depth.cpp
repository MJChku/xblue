// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
// A chain of forks in the window dependency graph must not nest tasks on one
// thread's stack. Each fork routes two overlapping windows that become ready
// together. While one thread sleeps on independent roots, libgomp's full task
// queue runs new tasks immediately on the creating thread. Without bounded
// nesting, 1,600 forks used about 950 KB of stack (merge review 1).
#include "brx/route_windows.hpp"
#include <cassert>

int main() {
  constexpr int roots = 240, forks = 1600, cell = 8192;
  constexpr uintptr_t limit = 64 << 10;
  DIEX = (4 * (roots + forks) + 16) * cell;
  DIEY = 16 * cell;

  vector<array<int, 4>> boxes;
  for (int i = 0; i < roots; ++i)
    boxes.push_back({4 * i * cell, 0, (4 * i + 3) * cell, 3 * cell});
  for (int i = 0; i < forks; ++i) {
    int x = 4 * (roots + i);
    boxes.push_back({x * cell, 0, (x + 5) * cell, 4 * cell});
    boxes.push_back({x * cell, 4 * cell, (x + 3) * cell, 7 * cell});
  }

  vector<atomic<char>> done(boxes.size());
  array<uintptr_t, 2> lowest{UINTPTR_MAX, UINTPTR_MAX}, highest{};
  routeWindows(
      static_cast<int>(boxes.size()), 2, [&](int i) { return boxes[i]; },
      [&](int i) {
        const int thread = omp_get_thread_num();
        if (i < roots) {
          if (thread == 1)
            this_thread::sleep_for(chrono::milliseconds(5));
        } else {
          // Fork k's lower window follows fork k - 1's lower window, and its
          // upper window follows its own lower window.
          int fork = (i - roots) / 2;
          bool upper = (i - roots) % 2;
          assert(upper ? done[i - 1].load() : fork == 0 || done[i - 2].load());
          char marker;
          const auto address = reinterpret_cast<uintptr_t>(&marker);
          lowest[thread] = min(lowest[thread], address);
          highest[thread] = max(highest[thread], address);
        }
        done[i].store(1);
      });
  for (auto &d : done)
    assert(d.load());
  for (int thread = 0; thread < 2; ++thread)
    if (highest[thread]) {
      cout << "Thread " << thread << " stack span " << highest[thread] - lowest[thread] << " bytes\n";
      assert(highest[thread] - lowest[thread] < limit);
    }
}
