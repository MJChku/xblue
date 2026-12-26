// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "../technology.hpp"
// Isolated reproducer for a provisional via beside an existing cut. Real
// cuts, duplicate tentative claims and rollback must be distinguishable.
#include "brx/occupancy.hpp"
#include <cassert>
int main() {
  loadTechnology();
  // Independent writers may allocate adjacent buckets in the same sparse page.
  BucketGrid<int> sparse;
  constexpr size_t limit = (1u << 22) + 65;
  sparse.reset(limit);
#pragma omp parallel for num_threads(4)
  for (int i = 0; i < 64; ++i)
    sparse.write(limit - 64 + i).push_back(i);
  int visited = 0;
  sparse.visit(limit - 63, limit, [&](size_t index, const vector<int> &values) {
    ++visited;
    assert(values.size() == 1 && values[0] == int(index - (limit - 64)));
  });
  assert(visited == 63 && sparse[0].empty());
  sparse.reset(1);
  assert(sparse[0].empty());
  DIEX = DIEY = 1000 * KS;
  for (int l = 0; l < 3; ++l) {
    TIX[l].assign(DIEX + 1, -1);
    for (int t = 360; t < DIEX; t += rule::pitch[l] * KS) {
      TIX[l][t] = TRK[l].size();
      TRK[l].push_back(t);
    }
  }
  CutGrid grid;
  grid.init(1);
  grid.add(360, 360, 1, true);
  assert(grid.check(360, 360, 1) == 0 && grid.check(360, 360, 2) < 0);
  grid.add(360, 360, 1);
  assert(grid.check(360, 360, 1) == 1);
  grid.del(360, 360, 1, true);
  assert(grid.check(360, 360, 1) == 1);
  grid.del(360, 360, 1);
  assert(grid.check(360, 360, 2) == 0);
  // Check the crossing index against the authoritative cut buckets,
  // including off-grid geometry, duplicate claims and counter saturation.
  for (int k : {1, 2}) {
    CutGrid indexed, buckets;
    indexed.init(k);
    buckets.init(k);
    buckets.crossingCuts.clear();
    auto check = [&] {
      for (int x : TRK[indexed.xLayer])
        for (int y : TRK[indexed.yLayer])
          for (int net : {1, 2})
            assert(indexed.check(x, y, net) == buckets.check(x, y, net));
    };
    for (auto *g : {&indexed, &buckets}) {
      g->add(360, 360, 1);
      for (int i = 0; i < 140; ++i)
        g->add(361, 360, 2, true);
    }
    check();
    for (auto *g : {&indexed, &buckets})
      for (int i = 0; i < 140; ++i)
        g->del(361, 360, 2, true);
    check();
    indexed.clearCuts();
    buckets.clearCuts();
    check();
  }
  assert(rule::fixedSideSpacing(1, 34) == 18);
  assert(rule::fixedSideSpacing(2, 24) == 24);
  assert(rule::fixedSideSpacing(2, 120) == 72);
  assert(rule::shortOverlap(2, 0, 100 * KS, 57 * KS, 200 * KS));
  assert(!rule::shortOverlap(2, 0, 100 * KS, 56 * KS, 200 * KS));
  assert(rule::cutConflict(0, 36 * KS, 36 * KS));
  assert(!rule::cutConflict(0, 39 * KS, 36 * KS));
}
