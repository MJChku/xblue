// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/worker.hpp"
#include "brx/window_rules.hpp"
namespace brx {
namespace {
class Population {
  vector<int> ids;
  unsigned seed;
  array<Stat, countMoves> stats{};
  vector<unsigned> stamps;
  unsigned epoch = 0;

public:
  explicit Population(unsigned key) : seed(key), stamps(NETS.size()) {
    for (int id = 0; id < int(NETS.size()); ++id)
      if (movable(id) && !layouts[id].runs.empty())
        ids.push_back(id);
  }
  double tExplore = 0, tCross = 0;
  CommitCosts costs;
  DependencySearch dependencies;
  // Dirty-set scheduling: a chain after the first revisits only nets whose
  // trees lie near geometry the previous chain changed. The grid marks cells
  // under each published write footprint, widened by the move search reach.
  int cell = 2000 * KS, nx = 0, ny = 0, halo = 1000 * KS;
  vector<char> dirty, marking;
  bool measureOnly = false;
  int dirtyDef = 2;
  vector<char> activeMark, chainTouched, prevTouched;
  vector<char> marks[3];
  size_t batchSize(size_t population) const {
    // Large designs (BoomCore: 3850) commit through dependency levels, so a
    // wide batch costs little serial time; small designs keep 128.
    size_t wide = population / 64, batch = wide >= 512 ? wide : 128;
    if (const char *e = getenv("BRX_BATCH"))
      batch = atoi(e);
    return batch;
  }
  void mark(Box b) {
    if (b.empty())
      return;
    int x0 = max(0, (b.x0 - halo) / cell), x1 = min(nx - 1, max(0, (b.x1 + halo) / cell));
    int y0 = max(0, (b.y0 - halo) / cell), y1 = min(ny - 1, max(0, (b.y1 + halo) / cell));
    for (int x = x0; x <= x1; ++x)
      for (int y = y0; y <= y1; ++y)
        marking[size_t(x) * ny + y] = 1;
  }
  bool near(const Box &b) const {
    if (b.empty())
      return false;
    int x0 = max(0, b.x0 / cell), x1 = min(nx - 1, max(0, b.x1 / cell));
    int y0 = max(0, b.y0 / cell), y1 = min(ny - 1, max(0, b.y1 / cell));
    for (int x = x0; x <= x1; ++x)
      for (int y = y0; y <= y1; ++y)
        if (dirty[size_t(x) * ny + y])
          return true;
    return false;
  }
  // Chain-to-chain active sets. def 0: near changed geometry; 1: nets the
  // previous chain improved; 2: union of both.
  vector<char> activeMarks(int def) {
    vector<char> keep(NETS.size());
    if (def != 1) {
#pragma omp parallel for schedule(dynamic, 1024)
      for (size_t k = 0; k < ids.size(); ++k)
        keep[ids[k]] = near(treeBox(layouts[ids[k]]));
    }
    if (def != 0)
      for (int id : ids)
        keep[id] |= prevTouched[id];
    return keep;
  }
  vector<int> activeSet(int def) {
    dirty.swap(marking);
    fill(marking.begin(), marking.end(), 0);
    prevTouched.swap(chainTouched);
    chainTouched.assign(NETS.size(), 0);
    if (measureOnly)
      for (int d = 0; d < 3; ++d)
        marks[d] = activeMarks(d);
    auto keep = activeMarks(def);
    vector<int> out;
    for (int id = 0; id < int(NETS.size()); ++id)
      if (keep[id] && movable(id) && !layouts[id].runs.empty())
        out.push_back(id);
    return out;
  }
  void pass(Phase phase, size_t visits, vector<int> &set) {
    if (set.empty())
      return;
    double t0 = now();
    tExplore = tCross = 0;
    crossTimes = {};
    mt19937 order(mix(seed + epoch));
    shuffle(set.begin(), set.end(), order);
    // Siblings read exactly the same board for the whole batch. Sorting
    // publication by logical worker number decouples commits from OMP timing.
    // Siblings of one batch wait for the slowest of them, so large designs
    // use proportionally wider batches. Small designs keep 128.
    size_t batch = batchSize(ids.size());
    size_t published_ = 0, outside = 0, inside[3] = {0, 0, 0};
    vector<char> touched(NETS.size());
    for (size_t base = 0; base < visits; base += batch) {
      int n = min<size_t>(batch, visits - base);
      vector<Child> siblings(n);
      double ta = now();
      // Start the largest trees first so the batch barrier waits less.
      vector<std::pair<size_t, int>> lpt(n);
      for (int i = 0; i < n; ++i) {
        int id = set[(base + i) % set.size()];
        lpt[i] = {layouts[id].runs.size() + layouts[id].cuts.size(), i};
      }
      stable_sort(lpt.begin(), lpt.end(), [](auto a, auto b) { return a.first > b.first; });
      double tb = 0;
      // Commit in dependency levels. Child i depends on an earlier sibling j
      // when their old or new geometry lies within reach; the sequential order only matters
      // along those edges, so each level settles in parallel against the
      // board holding every accepted lower level, then publishes in order.
      vector<int> level(n, -1);
      vector<vector<int>> after(n);
      int top = -1;
      const auto grid = CellGrid::die();
      vector<vector<int>> byLevel;
      vector<char> accepted(n);
      // One team settles and publishes every level. Settling order inside a
      // level does not matter, so children that must legalize again start
      // first. Publication keeps sibling order: each board structure has a
      // single owner thread replaying its edits in that order.
      vector<int> work;
      int freshFrom = 0;
      auto prepare = [&](const vector<int> &members) {
        work.clear();
        vector<int> fresh;
        for (int i : members) {
          auto &c = siblings[i];
          bool stale = false;
          for (const auto &[id, t] : c.best)
            stale |= stamps[id] == epoch;
          if (stale)
            continue;
          if (none_of(after[i].begin(), after[i].end(), [&](int j) { return accepted[j]; }))
            fresh.push_back(i);
          else
            work.push_back(i);
        }
        freshFrom = int(work.size());
        work.insert(work.end(), fresh.begin(), fresh.end());
      };
      double s0 = 0;
      // Bookkeeping of level L after its publication, then the next work list.
      auto finish = [&](int L, double s1) {
        for (int i : byLevel[L]) {
          auto &c = siblings[i];
          crossTimes.escapes += !c.escaped.empty();
          if (!accepted[i])
            continue;
          commit(c, stats, stamps, epoch);
          mark(c.writes);
          ++published_;
          if (measureOnly && !activeMark.empty() && !activeMark[set[(base + i) % set.size()]])
            ++outside;
          for (const auto &[id, t] : c.best)
            touched[id] = chainTouched[id] = 1;
          for (int d = 0; d < 3; ++d)
            if (measureOnly && !marks[d].empty() && marks[d][set[(base + i) % set.size()]])
              ++inside[d];
        }
        if (L < top)
          prepare(byLevel[L + 1]);
        double p1 = now();
        crossTimes.settle += s1 - s0;
        crossTimes.publish += p1 - s1;
        s0 = p1;
      };
      // One team explores, finds dependencies, settles and publishes the
      // whole batch: on a loaded machine, every new team costs a wait for
      // all of its threads to be scheduled.
      const int team = omp_get_max_threads();
      TeamBarrier sync;
      sync.resize(team);
      atomic<int> claimDeps{0}, claimExplore{0};
      LevelCommit levels(costs);
#pragma omp parallel num_threads(team)
      {
        unsigned T = omp_get_num_threads(), me = omp_get_thread_num();
        if (int(T) != team) {
          if (me == 0)
            sync.resize(T);
#pragma omp barrier
        }
        // Explore, largest first. A thread out of children counts itself
        // idle and runs at the barrier the tasks that large trees spawn.
        for (int k; (k = claimExplore.fetch_add(1, memory_order_relaxed)) < n;) {
          int i = lpt[k].second;
          int id = set[(base + i) % set.size()];
          siblings[i] = explore(id, mix(seed + epoch * 1000003u + unsigned(base + i)), phase, base + i);
          speculate(siblings[i]);
        }
        idleExplorers.fetch_add(1, memory_order_relaxed);
#pragma omp barrier
        // A child depends on every earlier sibling whose old or new geometry
        // lies within reach of its own: index every child's cells, then find
        // each child's earlier writers within one cell in parallel. Lists
        // hold children in sibling order.
        if (me == 0) {
          idleExplorers.store(0, memory_order_relaxed);
          tb = now();
          ++epoch;
          static const vector<size_t> none;
          dependencies.index(grid, n, [&](int i) -> const vector<size_t> & {
            return siblings[i].best.empty() ? none : siblings[i].cells;
          });
        }
        sync.wait();
        {
          vector<int> seen(n, -1);
          constexpr int chunk = 32;
          for (int first; (first = claimDeps.fetch_add(chunk, memory_order_relaxed)) < n;)
            for (int i = first; i < min(n, first + chunk); ++i)
              if (!siblings[i].best.empty())
                dependencies.find(i, siblings[i].cells, grid, seen, after[i]);
        }
        sync.wait();
        if (me == 0) {
          for (int i = 0; i < n; ++i) {
            auto &c = siblings[i];
            for (size_t m = 0; m < countMoves; ++m)
              stats[m].tried += c.visits[m];
            if (c.best.empty())
              continue;
            int lv = 0;
            for (int j : after[i])
              lv = max(lv, level[j] + 1);
            level[i] = lv;
            top = max(top, lv);
          }
          byLevel.assign(top + 1, {});
          for (int i = 0; i < n; ++i)
            if (level[i] >= 0)
              byLevel[level[i]].push_back(i);
          crossTimes.levels += top + 1;
          if (top >= 0)
            prepare(byLevel[0]);
          levels.start(top, work.size(), T);
          s0 = now();
        }
        sync.wait();
        vector<Patch *> out;
        vector<vector<BoardOp> *> outOps;
        auto hooks = commitHooks(
            [&](size_t k) { accepted[work[k]] = settle(siblings[work[k]], int(k) >= freshFrom); },
            [&] { return work.size(); },
            [&](int L) {
              out.clear();
              outOps.clear();
              size_t items = 0;
              for (int i : byLevel[L])
                if (accepted[i]) {
                  out.push_back(&siblings[i].best);
                  outOps.push_back(&siblings[i].ops);
                  items += siblings[i].ops.size();
                }
              return items;
            },
            [&] {
              for (auto p : out)
                publish(*p);
            },
            [&](int phase) { publishOwned(out, outOps, phase, T, me); }, finish, [] { return now(); },
            [&] { sync.wait(); });
        levels.run(T, me, hooks);
      }
      tExplore += tb - ta;
      tCross += now() - tb;
    }
    cerr << "[refine] phase " << int(phase) << " visits " << visits << " " << fixed << setprecision(3) << now() - t0
         << " s (explore " << tExplore << ", cross " << tCross << " settle " << crossTimes.settle << " levels "
         << crossTimes.levels << " publish " << crossTimes.publish << " escapes " << crossTimes.escapes
         << ") accepted " << published_ << " nets "
         << count(touched.begin(), touched.end(), 1) << "/" << set.size();
    if (measureOnly && !marks[0].empty())
      cerr << " accepted-in geo " << inside[0] << " touched " << inside[1] << " both " << inside[2];
    cerr << "\n";
  }
  size_t sinksOf(const vector<int> &set) const {
    size_t sinks = 0;
    for (int id : set)
      sinks += NETS[id].terms.size() - 1;
    return sinks;
  }
  void run() {
    if (const char *e = getenv("BRX_CELL"))
      cell = atoi(e) * KS;
    if (const char *e = getenv("BRX_HALO"))
      halo = atoi(e) * KS;
    nx = DIEX / cell + 1;
    ny = DIEY / cell + 1;
    dirty.assign(size_t(nx) * ny, 0);
    chainTouched.assign(NETS.size(), 0);
    marking = dirty;
    const char *mode = getenv("BRX_DIRTY");
    if (const char *e = getenv("BRX_DIRTYDEF"))
      dirtyDef = atoi(e);
    bool useDirty = false;
    if (mode)
      useDirty = atoi(mode) != 0, measureOnly = atoi(mode) == 2;
    pass(Phase::buildTrees, ids.size(), ids);
    pass(Phase::straighten, ids.size(), ids);
    for (int chain = 0; chain < 6; ++chain) {
      double c0 = now();
      vector<int> active, *set = &ids;
      if (chain > 0 && useDirty) {
        active = activeSet(dirtyDef);
        if (!measureOnly)
          set = &active;
      } else {
        fill(marking.begin(), marking.end(), 0);
        chainTouched.assign(NETS.size(), 0);
      }
      size_t live = chain > 0 && useDirty ? active.size() : ids.size();
      pass(Phase::walk, (sinksOf(*set) + 7) / 8, *set);
      pass(Phase::polish, set->size(), *set);
      cerr << "[chain] " << chain << " " << fixed << setprecision(3) << now() - c0 << " s, active " << live << "/"
           << ids.size() << "\n";
    }
    // Wide batches see fewer sibling commits per pass; closing polishes
    // recover that at a fraction of the time the wide batches save.
    int closing = batchSize(ids.size()) > 128 ? 2 : 0;
    if (const char *e = getenv("BRX_CLOSE"))
      closing = atoi(e);
    for (int k = 0; k < closing; ++k)
      pass(Phase::polish, ids.size(), ids);
    for (size_t i = 0; i < countMoves; ++i)
      cout << "move " << moves[i].name << " " << stats[i].tried << " " << stats[i].accepted << " "
           << stats[i].saved.wire << " " << stats[i].saved.vias << "\n";
  }
};
} // namespace
} // namespace brx
namespace {
// Report witnesses and stranded cut plates that survive the final V5 fit.
void audit(const char *stage) {
  if (anyNdr)
    brx::ndrAudit(stage, true, true);
  {
    static const brx::Patch empty;
    brx::View view{empty, empty};
    size_t residual = 0;
    int count = int(brx::layouts.size());
    vector<decltype(brx::windowErrors(0, brx::layouts[0], view))> found(count);
#pragma omp parallel for schedule(dynamic, 512)
    for (int id = 0; id < count; ++id) {
      auto errors = brx::windowErrors(id, brx::layouts[id], view);
      auto physical = brx::physicalErrors(id, brx::layouts[id], view);
      errors.insert(physical.begin(), physical.end());
      found[id] = move(errors);
    }
    for (int id = 0; id < count; ++id) {
      const auto &errors = found[id];
      residual += errors.size();
      for (auto w : errors)
        cerr << "[audit " << stage << "] " << NETS[id].name << " M" << w.layer + 2 << " track " << w.track << " along "
             << w.along << " neighbor " << (w.neighbor >= 0 ? NETS[w.neighbor].name : to_string(w.neighbor))
             << "\n";
    }
    // A cut whose upper (k >= 1) plate has no same-net run on that layer.
    size_t bare = 0;
    for (int id = 0; id < int(brx::layouts.size()); ++id) {
      const auto &t = brx::layouts[id];
      for (auto v : t.cuts)
        for (int l : {v.k - 1, v.k}) {
          if (l < 1 || l >= NL)
            continue;
          int tr = brx::cross(l, v), a = brx::along(l, v);
          bool covered = false;
          for (auto s : t.runs)
            covered |= s.L == l && s.t == tr && s.a - LI[l].pad <= a && a <= s.b + LI[l].pad;
          for (auto s : NETS[id].leads)
            covered |= s.L == l && s.t == tr && s.a - LI[l].pad <= a && a <= s.b + LI[l].pad;
          for (auto s : NETS[id].accessLandings)
            covered |= s.L == l && s.t == tr && s.a - LI[l].pad <= a && a <= s.b + LI[l].pad;
          if (!covered && ++bare <= 20)
            cerr << "[audit " << stage << "] bare M" << l + 2 << " plate " << NETS[id].name << " V" << v.k + 1 << " "
                 << v.y / KS << " " << v.x / KS << "\n";
        }
    }
    cerr << "[audit " << stage << "] residual " << residual << " bare " << bare << "\n";
  }
}
} // namespace
void refine(unsigned seed) {
  double t0 = now(), t, c = cpuNow();
  auto lap = [&](const char *what) {
    double n = now(), cn = cpuNow();
    cerr << "[time] " << what << " " << fixed << setprecision(3) << n - t << " s\n";
    cerr << "[cpu] " << what << " " << fixed << setprecision(3) << cn - c << " s\n";
    t = n, c = cn;
  };
  t = t0;
  brx::prepareBoard();
  lap("prepareBoard");
  brx::Population(seed).run();
  lap("population");
  if (anyNdr && getenv("BRX_NDRDBG"))
    brx::ndrAudit("population", true);
  brx::repairEndcaps();
  lap("repairEndcaps");
  if (anyNdr && getenv("BRX_NDRDBG"))
    brx::ndrAudit("repairEndcaps", true);
  brx::lowerV5Branches();
  lap("lowerV5Branches");
  if (anyNdr && getenv("BRX_NDRDBG"))
    brx::ndrAudit("lowerV5Branches", true);
  brx::closeWindows();
  lap("closeWindows");
  if (anyNdr && getenv("BRX_NDRDBG"))
    brx::ndrAudit("closeWindows", true);
  if (brx::fitV5Ends()) {
    lap("fitV5Ends");
    auto repaired = brx::closeLandings();
    lap("closeLandings");
    brx::refitLandings(repaired);
  }
  lap("fitV5Ends");
  // A V5 written as the default VIA56 is a V5.M6.AUX.2 violation that
  // check_drc does not see: never emit one.
  if (int left = brx::unfittedLandings())
    throw runtime_error(to_string(left) + " V5 landing(s) cannot land flush on an M6 wire end (V5.M6.AUX.2)"
                        " after landing closure; no default VIA56 is written");
  audit("final");
  lap("audit");
  brx::exportBoard();
  lap("exportBoard");
}
