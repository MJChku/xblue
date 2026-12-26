// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/commit_cells.hpp"
#include <cassert>
#include <malloc.h>
using namespace brx;

// Refinement commit scheduling and dependency cells. Built with the float
// and signed-overflow sanitizers, which abort on the first report.

// Heap bytes in use and their peak, for the memory bounds below.
static atomic<long> heapLive{0}, heapPeak{0};
void *operator new(size_t n) {
  void *p = malloc(n ? n : 1);
  if (!p)
    throw bad_alloc();
  long now = heapLive += long(malloc_usable_size(p));
  for (long peak = heapPeak; now > peak && !heapPeak.compare_exchange_weak(peak, now);)
    ;
  return p;
}
void operator delete(void *p) noexcept {
  if (p) {
    heapLive -= long(malloc_usable_size(p));
    free(p);
  }
}
void operator delete(void *p, size_t) noexcept { operator delete(p); }
// Peak heap growth while f runs.
template <class F> long heapGrowth(F f) {
  long base = heapLive;
  heapPeak = base;
  f();
  return heapPeak - base;
}

// A batch of levels for the production scheduler, run by a team of T
// threads. items[L]: board edits of each child of level L.
struct Levels {
  vector<vector<size_t>> items;
  vector<int> spread;                  // levels published by the owned path
  vector<int> finished;                // levels in finishing order
  vector<atomic<int>> settled, published;
  vector<int> first;                   // first child of each level
  explicit Levels(vector<vector<size_t>> v) : items(move(v)), settled(0), published(0) {
    int n = 0;
    for (auto &l : items)
      first.push_back(n), n += int(l.size());
    settled = vector<atomic<int>>(n);
    published = vector<atomic<int>>(n);
  }
};
static void runLevels(Levels &b, CommitCosts &costs, unsigned T) {
  TeamBarrier sync;
  sync.resize(T);
  LevelCommit commit(costs);
  int top = int(b.items.size()) - 1, current = 0;
  commit.start(top, b.items[0].size(), T);
  vector<thread> team;
  for (unsigned me = 0; me < T; ++me)
    team.emplace_back([&, me] {
      int collected = -1;
      auto hooks = commitHooks(
          [&](size_t k) { ++b.settled[b.first[current] + int(k)]; }, [&] { return b.items[current].size(); },
          [&](int L) {
            collected = L;
            size_t n = 0;
            for (size_t e : b.items[L])
              n += e;
            return n;
          },
          [&] {
            for (size_t k = 0; k < b.items[collected].size(); ++k)
              ++b.published[b.first[collected] + int(k)];
          },
          [&](int phase) {
            if (phase == 2 && me == 0) {
              b.spread.push_back(collected);
              for (size_t k = 0; k < b.items[collected].size(); ++k)
                ++b.published[b.first[collected] + int(k)];
            }
          },
          [&](int L, double) {
            b.finished.push_back(L);
            if (L < top)
              current = L + 1;
          },
          [] { return 0.0; }, [&] { sync.wait(); });
      commit.run(T, me, hooks);
    });
  for (auto &t : team)
    t.join();
  for (size_t L = 0; L < b.items.size(); ++L)
    assert(b.finished[L] == int(L));
  assert(b.finished.size() == b.items.size());
  for (auto &c : b.settled)
    assert(c == 1);
  for (auto &c : b.published)
    assert(c == 1);
}

int main() {
  // A one-thread team never spreads, even once a serial cost per edit is
  // known and the barrier estimate is still zero (0/0 before).
  CommitCosts costs;
  costs.perItem = 1e-7;
  assert(costs.spreadFrom(1) == SIZE_MAX);
  assert(costs.spreadFrom(0) == SIZE_MAX);
  assert(costs.spreadFrom(2) == CommitCosts::minSpread);
  costs.barrier = 1e-3;
  size_t from = costs.spreadFrom(16);
  assert(from > CommitCosts::minSpread && from < size_t(1e12));
  costs.barrier = 1e30; // a stalled machine: no finite threshold overflows
  assert(costs.spreadFrom(16) == size_t(1e12));
  costs.unspread = CommitCosts::resample; // a due resample spreads the next eligible level
  assert(costs.spreadFrom(16) == CommitCosts::minSpread);

  // A 50 mm square die has 50,001 x 50,001 cells, more than int holds.
  DIEX = DIEY = 50000 * reachCell;
  auto grid = CellGrid::die();
  assert(grid.cols == 50001 && grid.rows == 50001);
  size_t corner = grid.at(DIEX, DIEY);
  assert(corner == size_t(50000) * 50001 + 50000 && corner > size_t(INT_MAX));
  size_t count = 0;
  grid.neighbors(corner, [&](size_t v) {
    assert(v < grid.cols * grid.rows);
    ++count;
  });
  assert(count == 4);
  // Siblings in adjacent cells near the far corner depend on each other;
  // the bottom cell of one column is not a neighbor of the top of the last.
  DependencySearch search;
  vector<vector<size_t>> cells = {{grid.at(DIEX - reachCell, DIEY)},
                                  {grid.at(DIEX, DIEY - reachCell)},
                                  {grid.at(DIEX - 5 * reachCell, 0)},
                                  {grid.at(DIEX - 6 * reachCell, DIEY)}};
  search.index(grid, int(cells.size()), [&](int i) -> const vector<size_t> & { return cells[i]; });
  vector<int> seen(cells.size(), -1), out;
  search.find(1, cells[1], grid, seen, out);
  assert((out == vector<int>{0}));
  out.clear();
  search.find(2, cells[2], grid, seen, out);
  assert(out.empty());
  out.clear();
  search.find(3, cells[3], grid, seen, out);
  assert(out.empty());

  // A long bus: 128 parallel runs share 2,000 cells. Each predecessor is
  // recorded once per child, not once per shared cell (26M IDs before).
  DIEX = DIEY = 4000 * reachCell;
  grid = CellGrid::die();
  const int n = 128, length = 2000;
  vector<size_t> bus;
  for (int k = 0; k < length; ++k)
    bus.push_back(grid.at(1000 * reachCell, k * reachCell));
  search.index(grid, n, [&](int) -> const vector<size_t> & { return bus; });
  seen.assign(n, -1);
  for (int i = 0; i < n; ++i) {
    vector<int> deps;
    search.find(i, bus, grid, seen, deps);
    assert(int(deps.size()) == i);
    for (int j = 0; j < i; ++j)
      assert(deps[j] == j);
    assert(deps.capacity() <= size_t(2 * i + 16));
  }

  // One 2 mm run, along y and along x. Along x consecutive cells are a
  // column (4,001 IDs) apart; the directory must not grow with the spacing
  // (192 MB of writer pages before). A sibling beside the run depends on it.
  for (bool alongX : {false, true}) {
    vector<vector<size_t>> run(2);
    for (int k = 0; k < length; ++k) {
      int a = 1000 * reachCell + k * reachCell, b = 1000 * reachCell;
      run[0].push_back(alongX ? grid.at(a, b) : grid.at(b, a));
    }
    run[1] = {alongX ? grid.at(1500 * reachCell, 1001 * reachCell) : grid.at(1001 * reachCell, 1500 * reachCell)};
    DependencySearch fresh;
    long growth = heapGrowth([&] {
      fresh.index(grid, 2, [&](int i) -> const vector<size_t> & { return run[i]; });
    });
    assert(growth < (1 << 20));
    vector<int> s2(2, -1), d;
    fresh.find(1, run[1], grid, s2, d);
    assert((d == vector<int>{0}));
  }

  // 2,048 parallel 2 mm tracks at 36 nm pitch: 4,096,000 writer entries in
  // 148,000 cells. The table follows the distinct cells, not the entries
  // (96 MiB of slots before; the writer pool itself is 16 MB).
  {
    const int tracks = 2048;
    vector<vector<size_t>> runs(tracks);
    for (int i = 0; i < tracks; ++i)
      for (int k = 1; k <= length; ++k)
        runs[i].push_back(grid.at((45 + 36 * i) * KS, k * reachCell));
    DependencySearch fresh;
    long growth = heapGrowth([&] {
      fresh.index(grid, tracks, [&](int i) -> const vector<size_t> & { return runs[i]; });
    });
    assert(growth < (40 << 20));
    vector<int> s2(tracks, -1), d;
    fresh.find(tracks - 1, runs.back(), grid, s2, d);
    assert(d.size() == 48);
  }
  // Pool offsets past 2^32 entries: lists of 2^32 - 2 and 2 writers. The
  // last list is [2^32 - 2, 2^32); 32-bit offsets wrapped it to [2^32 - 2, 0)
  // and dropped the dependency between its two writers.
  {
    using Offset = DependencySearch::Offset;
    vector<Offset> start = {0, Offset((size_t(1) << 32) - 2), 2};
    DependencySearch::ranges(start);
    auto [first, end] = DependencySearch::range(start, 1);
    assert(size_t(first) == 4294967294u && size_t(end) == size_t(1) << 32);
    auto [first0, end0] = DependencySearch::range(start, 0);
    assert(size_t(first0) == 0 && size_t(end0) == 4294967294u);
  }
  // A 12,000-cell run along x steps cell IDs by the row count. Lookups of
  // the run and its neighbors stay short at any row count (about 1,300
  // inspected slots per lookup at 28,657 rows before, 1.5 at 28,658).
  for (size_t rows : {28656, 28657, 28658, 46368, 46369}) {
    CellGrid g{12002, rows};
    vector<size_t> run;
    for (size_t x = 1; x <= 12000; ++x)
      run.push_back(x * rows + 64);
    DependencySearch fresh;
    fresh.index(g, 1, [&](int) -> const vector<size_t> & { return run; });
    size_t lookups = 0, inspected = 0;
    for (size_t u : run)
      g.neighbors(u, [&](size_t v) { ++lookups, inspected += fresh.probes(v); });
    assert(inspected < 4 * lookups);
  }

  // The production scheduler on a four-thread team with fixed costs and a
  // stopped clock. Every child settles and publishes once, levels in order.
  const unsigned T = 4;
  {
    // Level 0 is a team level and honours an elevated spread threshold.
    CommitCosts c;
    c.barrier = 1, c.perItem = 1e-6, c.perSettle = 1;
    assert(c.spreadFrom(T) > 1000);
    Levels b({vector<size_t>(8, 125), vector<size_t>(8, 125)});
    runLevels(b, c, T);
    assert(b.spread.empty());
  }
  {
    // A low threshold spreads level 0.
    CommitCosts c;
    c.barrier = 1e-6, c.perItem = 1, c.perSettle = 1;
    Levels b({vector<size_t>(8, 125)});
    runLevels(b, c, T);
    assert((b.spread == vector<int>{0}));
  }
  for (bool serial : {true, false}) {
    // Levels of 256 edits under a high threshold: 64 publish unspread, the
    // next is spread to resample the barrier, then the count starts again.
    // Serial levels hand that level to the team after settling it.
    CommitCosts c;
    c.barrier = 1, c.perItem = 1e-6, c.perSettle = serial ? 1e-9 : 1;
    vector<vector<size_t>> items(140, serial ? vector<size_t>(2, 128) : vector<size_t>(8, 32));
    Levels b(items);
    runLevels(b, c, T);
    assert((b.spread == vector<int>{64, 129}));
  }
  // A one-thread team settles and publishes everything serially.
  {
    CommitCosts c;
    c.barrier = 1, c.perItem = 1e-6, c.perSettle = 1;
    Levels b(vector<vector<size_t>>(70, vector<size_t>(8, 32)));
    runLevels(b, c, 1);
    assert(b.spread.empty());
  }
  puts("refinement commit cells and policy passed");
}
