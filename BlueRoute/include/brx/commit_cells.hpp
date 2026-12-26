// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/tech.hpp"
#include <sched.h>
namespace brx {
// Refinement commit: dependency cells and the scheduling policy of a batch.
// Reach-sized cells: geometry within reach of a cell lies in its 3 x 3
// neighborhood. Cell IDs are flattened column-major in size_t; a large die
// has more cells than int holds.
constexpr int reachCell = 1000 * KS;
struct CellGrid {
  size_t cols = 1, rows = 1;
  static CellGrid die() { return {size_t(DIEX / reachCell) + 1, size_t(DIEY / reachCell) + 1}; }
  size_t at(int x, int y) const {
    return size_t(clamp(x, 0, DIEX) / reachCell) * rows + size_t(clamp(y, 0, DIEY) / reachCell);
  }
  // Every in-bounds cell of the 3 x 3 neighborhood of u, u included.
  template <class F> void neighbors(size_t u, F f) const {
    size_t x = u / rows, y = u % rows;
    for (size_t nx = x ? x - 1 : 0; nx <= x + 1 && nx < cols; ++nx)
      for (size_t ny = y ? y - 1 : 0; ny <= y + 1 && ny < rows; ++ny)
        f(nx * rows + ny);
  }
};
// For each child, the earlier children with a cell in its neighborhood.
// Writer lists are stored only for occupied cells: an open-addressing table
// maps a cell to its list, and the lists lie back to back in one pool. The
// table grows with the distinct cells the batch touches, however many
// children share them and however far apart they lie on the die.
class DependencySearch {
public:
  // List IDs and writer-pool offsets: a batch can hold 2^32 entries or more.
  using Offset = size_t;
  // start[d + 1] holds list d's writer count, start[0] is 0; turns the counts
  // into offsets.
  static void ranges(vector<Offset> &start) {
    for (size_t d = 1; d < start.size(); ++d)
      start[d] += start[d - 1];
  }
  // List d is writers[first, end).
  static std::pair<Offset, Offset> range(const vector<Offset> &start, Offset d) { return {start[d], start[d + 1]}; }

private:
  static constexpr size_t empty = SIZE_MAX;
  vector<size_t> keys;   // cell of each table slot, or empty
  vector<Offset> listOf; // list of each occupied slot
  vector<Offset> start;  // list d is range(start, d)
  vector<int> writers;
  unsigned bits = 0;
  // Cell IDs step by the row count along x; a full-width mixer keeps any
  // stride from clustering the home slots.
  static uint64_t mix(uint64_t z) {
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ull;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBull;
    return z ^ (z >> 31);
  }
  size_t home(size_t u) const { return size_t(mix(u) >> (64 - bits)); }
  size_t slot(size_t u) const {
    size_t mask = keys.size() - 1, h = home(u);
    while (keys[h] != empty && keys[h] != u)
      h = (h + 1) & mask;
    return h;
  }
  void reset(unsigned b) {
    bits = b;
    keys.assign(size_t(1) << bits, empty);
    listOf.assign(keys.size(), 0);
  }
  // Doubles the table; occupied slots stay at most half of it.
  void grow() {
    vector<size_t> k = move(keys);
    vector<Offset> l = move(listOf);
    reset(bits + 1);
    for (size_t h = 0; h < k.size(); ++h)
      if (k[h] != empty) {
        size_t s = slot(k[h]);
        keys[s] = k[h];
        listOf[s] = l[h];
      }
  }

public:
  // cells(i): the cells of child i, empty for a child that edits nothing.
  template <class Cells> void index(const CellGrid &, int n, Cells cells) {
    reset(4);
    start.assign(1, 0);
    for (int i = 0; i < n; ++i)
      for (size_t u : cells(i)) {
        size_t h = slot(u);
        if (keys[h] == empty) {
          if (2 * start.size() > keys.size()) {
            grow();
            h = slot(u);
          }
          keys[h] = u;
          listOf[h] = start.size() - 1;
          start.push_back(0);
        }
        ++start[listOf[h] + 1];
      }
    ranges(start);
    writers.resize(start.back());
    // start[d] is list d's cursor while filling, then its end: shift back.
    for (int i = 0; i < n; ++i)
      for (size_t u : cells(i))
        writers[start[listOf[slot(u)]]++] = i;
    for (size_t d = start.size() - 1; d-- > 1;)
      start[d] = start[d - 1];
    start[0] = 0;
  }
  // Appends each earlier child once, ascending. seen has one entry per
  // child, starts below 0 and is reused across calls for different i.
  void find(int i, const vector<size_t> &cells, const CellGrid &grid, vector<int> &seen, vector<int> &out) const {
    if (writers.empty())
      return;
    for (size_t u : cells)
      grid.neighbors(u, [&](size_t v) {
        size_t h = slot(v);
        if (keys[h] == empty)
          return;
        auto [k, e] = range(start, listOf[h]);
        for (; k < e; ++k) {
          int j = writers[k];
          if (j >= i)
            break;
          if (seen[j] != i) {
            seen[j] = i;
            out.push_back(j);
          }
        }
      });
    sort(out.begin(), out.end());
  }
  // Table slots a lookup of u inspects, for probe-length tests.
  size_t probes(size_t u) const {
    size_t n = 1, mask = keys.size() - 1;
    for (size_t h = home(u); keys[h] != empty && keys[h] != u; h = (h + 1) & mask)
      ++n;
    return n;
  }
};
// Commit costs the leader observes; they steer scheduling only, never
// results. barrier: what one extra team barrier costs; perItem: serial
// publication time per board edit; perSettle: one serial settle; unspread:
// levels with at least minSpread edits published without spreading since
// the last spread.
struct CommitCosts {
  static constexpr size_t minSpread = 256, resample = 64;
  double barrier = 0, perItem = 0, perSettle = 0;
  size_t unspread = 0;
  // A level runs on the leader when settling it there costs less than the
  // barrier the team would need.
  bool serial(size_t children) const { return children < 2 || double(children) * perSettle < barrier; }
  // Fewest edits worth spreading over a team of T threads. A due resample
  // spreads the next eligible level so the barrier estimate stays current.
  size_t spreadFrom(unsigned T) const {
    if (T <= 1)
      return SIZE_MAX;
    if (perItem <= 0 || unspread >= resample)
      return minSpread;
    double from = 1.5 * barrier / (perItem * (1 - 1.0 / T));
    return from < 1e12 ? max(minSpread, size_t(from)) : size_t(1e12);
  }
};
// Barrier for the commit team. A level's work is often shorter than one
// scheduler time slice, so a waiter spins briefly and then yields its core:
// on a shared machine the thread it waits for may be the one that needs it.
class TeamBarrier {
  atomic<unsigned> arrived{0}, round{0};
  unsigned size = 1;

public:
  // Called by one thread while no other thread waits.
  void resize(unsigned n) { size = n; }
  void wait() {
    unsigned r = round.load(memory_order_acquire);
    if (arrived.fetch_add(1, memory_order_acq_rel) + 1 == size) {
      arrived.store(0, memory_order_relaxed);
      round.store(r + 1, memory_order_release);
      return;
    }
    for (int spin = 0; round.load(memory_order_acquire) == r; ++spin)
      if (spin < 128) {
#if defined(__x86_64__) || defined(__i386__)
        __builtin_ia32_pause();
#endif
      } else
        sched_yield();
  }
};
// What the commit of one batch's levels does with the batch. Every member is
// called on the leader (thread 0) except settle and collect in team rounds,
// publishOwned and wait, which every thread calls.
//   settle(k): settles item k of the current level's work list
//   work(): the size of that list
//   collect(L): gathers the accepted edits of level L, returns their count
//   publish(): publishes the collected edits on the calling thread
//   publishOwned(phase): this thread's share of an owned publication
//   finish(L, settled): bookkeeping of a published level; prepares L + 1
//   clock(): seconds; wait(): the team barrier
template <class Settle, class Work, class Collect, class Publish, class Owned, class Finish, class Clock, class Wait>
struct CommitHooks {
  Settle settle;
  Work work;
  Collect collect;
  Publish publish;
  Owned publishOwned;
  Finish finish;
  Clock clock;
  Wait wait;
};
template <class... F> CommitHooks<F...> commitHooks(F... f) { return {f...}; }
// Settles and publishes levels 0..top in order, each exactly once. A level
// runs on the leader when settling it there costs less than the barrier the
// team would need; such levels run back to back, so the team meets once for
// the whole run of them. Spreading publication costs one more barrier and
// pays off only above some number of board edits. Both limits follow the
// observed costs: on a loaded machine a barrier can last a time slice.
class LevelCommit {
  // team: the team settles and publishes the level; serial: the leader runs
  // levels back to back; publish: the leader settled the level and the team
  // publishes it.
  enum Kind { team_, serial_, publish_ };
  struct Round {
    int level;
    Kind kind;
    size_t spreadFrom;
  };
  // The leader writes the next round's entry while others may still read
  // this round's, so the shared round state alternates between two slots.
  Round rounds[2] = {{0, team_, SIZE_MAX}, {0, team_, SIZE_MAX}};
  CommitCosts &costs;
  atomic<int> claim{0};
  int top = -1;
  double handed = 0; // when a handed-over level finished settling

  static void blend(double &v, double x) { v = v > 0 ? 0.8 * v + 0.2 * x : x; }
  // A level of this many edits was published serially.
  void unspread(size_t items) { costs.unspread += items >= CommitCosts::minSpread; }

public:
  explicit LevelCommit(CommitCosts &c) : costs(c) {}
  // Leader, before a barrier that precedes run: levels 0..last, with level
  // 0's work list prepared.
  void start(int last, size_t work, unsigned T) {
    top = last;
    claim.store(0, memory_order_relaxed);
    rounds[0] = {0, costs.serial(work) ? serial_ : team_, costs.spreadFrom(T)};
  }
  template <class H> void run(unsigned T, unsigned me, H &h) {
    for (int round = 0;; ++round) {
      const Round now_ = rounds[round & 1];
      int L = now_.level;
      if (L > top)
        break;
      auto &next = rounds[(round + 1) & 1];
      if (now_.kind == serial_) {
        if (me == 0) {
          next = {top + 1, team_, SIZE_MAX};
          for (; L <= top && costs.serial(h.work()); ++L) {
            double s = h.clock();
            size_t m = h.work();
            for (size_t k = 0; k < m; ++k)
              h.settle(k);
            double s1 = h.clock();
            if (m)
              blend(costs.perSettle, (s1 - s) / m);
            size_t items = h.collect(L);
            // A level worth spreading, or a due resample, goes to the team.
            if (items >= costs.spreadFrom(T)) {
              handed = s1;
              next = {L, publish_, costs.spreadFrom(T)};
              break;
            }
            h.publish();
            double t = h.clock() - s1;
            if (items >= 64)
              blend(costs.perItem, t / items);
            unspread(items);
            h.finish(L, s1);
          }
          if (next.kind != publish_)
            next = {L, team_, costs.spreadFrom(T)};
        }
        h.wait();
        continue;
      }
      double s1 = 0;
      if (now_.kind == team_) {
        int m = int(h.work());
        for (int k; (k = claim.fetch_add(1, memory_order_relaxed)) < m;)
          h.settle(size_t(k));
        double w = me == 0 ? h.clock() : 0;
        h.wait();
        s1 = me == 0 ? h.clock() : 0;
        // With at most one settle per thread, the leader's wait beyond one
        // settle is the barrier itself.
        if (me == 0 && m <= int(T))
          blend(costs.barrier, max(0.0, s1 - w - costs.perSettle));
      } else
        s1 = handed;
      size_t items = h.collect(L);
      bool spread = T > 1 && items >= now_.spreadFrom;
      if (spread) {
        h.publishOwned(1);
        h.wait();
        h.publishOwned(2);
      }
      if (me == 0) {
        double p0 = h.clock();
        if (!spread)
          h.publish();
        double t = h.clock() - (spread ? s1 : p0);
        if (spread) {
          costs.unspread = 0;
          blend(costs.barrier, max(0.0, t - items * costs.perItem / T));
        } else {
          if (items >= 64)
            blend(costs.perItem, t / items);
          unspread(items);
        }
        h.finish(L, s1);
        next = {L + 1, costs.serial(h.work()) ? serial_ : team_, costs.spreadFrom(T)};
        claim.store(0, memory_order_relaxed);
      }
      h.wait();
    }
  }
};
} // namespace brx
