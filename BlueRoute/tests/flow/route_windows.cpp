// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/route_windows.hpp"
#include <cassert>

int main() {
  constexpr int shift = 6, width = 32, jobs = 2400;
  DIEX = DIEY = (width << shift) - 1;
  vector<array<int, 4>> boxes;
  vector<vector<pair<int, int>>> predecessors(jobs);
  array<int, width * width> last;
  last.fill(-1);
  mt19937 random(701);
  for (int job = 0; job < jobs; ++job) {
    int x = random() % width, y = random() % width;
    int x1 = min(width - 1, x + (job % 3 ? 0 : int(random() % 9)));
    int y1 = min(width - 1, y + (job % 5 ? 0 : int(random() % 7)));
    boxes.push_back({x << shift, y << shift, x1 << shift, y1 << shift});
    for (int i = x; i <= x1; ++i)
      for (int j = y; j <= y1; ++j) {
        int cell = i * width + j;
        predecessors[job].emplace_back(cell, last[cell]);
        last[cell] = job;
      }
  }
  for (int threads : {1, 2, 7, 4}) {
    array<atomic<int>, width * width> current;
    for (auto &entry : current)
      entry.store(-1);
    routeWindows<shift>(
        jobs, threads, [&](int job) { return boxes[job]; },
        [&](int job) {
          for (auto [cell, before] : predecessors[job]) {
            int previous = current[cell].exchange(job);
            assert(previous == before);
          }
        });
    for (size_t i = 0; i < current.size(); ++i)
      assert(current[i].load() == last[i]);
  }
}
