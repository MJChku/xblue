// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/twig_batches.hpp"
#include <cassert>

// A lower-priority twig must not step beside a higher-priority net that is
// stepping in the same sweep, even when their exact windows do not overlap.
int main() {
  DIEX = DIEY = 1 << 20;
  TwigBatches batches;
  vector<int> chosen;
  auto select = [&](const vector<array<int, 4>> &windows) {
    vector<int> offered(windows.size());
    iota(offered.begin(), offered.end(), 0);
    batches.select(offered, [&](int i) { return windows[i]; }, chosen);
    return chosen;
  };
  // Net 0 has priority. Net 1 is 10 um away and must wait; net 2 is far.
  array<int, 4> high{100000, 100000, 120000, 120000}, near{130000, 100000, 140000, 110000},
      far{600000, 600000, 610000, 610000};
  assert((select({high, near, far}) == vector<int>{0, 2}));
  // The sweep after the priority net finishes admits the neighbor.
  assert((select({near, far}) == vector<int>{0, 1}));
  // Priority follows the offered order, not window size or position.
  assert((select({near, high, far}) == vector<int>{0, 2}));
  // A waiting net claims nothing: a third net beyond it may step.
  array<int, 4> beyond{170000, 100000, 180000, 110000};
  assert((select({high, near, beyond}) == vector<int>{0, 2}));
  // Selection does not depend on earlier sweeps.
  assert((select({high, near, far}) == vector<int>{0, 2}));
}
