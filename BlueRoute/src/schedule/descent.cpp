// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include <cstdlib>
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
  void pass(Phase phase, size_t visits) {
    if (ids.empty())
      return;
    mt19937 order(mix(seed + epoch));
    shuffle(ids.begin(), ids.end(), order);
    // Siblings read exactly the same board for the whole batch. Sorting
    // publication by logical worker number decouples commits from OMP timing.
    constexpr int batch = 128;
    for (size_t base = 0; base < visits; base += batch) {
      int n = min<size_t>(batch, visits - base);
      vector<Child> siblings(n);
#pragma omp parallel for schedule(dynamic, 1)
      for (int i = 0; i < n; ++i) {
        int id = ids[(base + i) % ids.size()];
        siblings[i] = explore(id, mix(seed + epoch * 1000003u + unsigned(base + i)), phase, base + i);
      }
      ++epoch;
      for (auto &c : siblings) {
        crossChild(c, stats, stamps, epoch);
      }
    }
  }
  void run() {
    size_t sinks = 0;
    for (int id : ids)
      sinks += NETS[id].terms.size() - 1;
    pass(Phase::buildTrees, ids.size());
    pass(Phase::straighten, ids.size());
    const char *chainsEnv = getenv("BRX_CHAINS");
    const int chains = chainsEnv ? atoi(chainsEnv) : 3;
    for (int chain = 0; chain < chains; ++chain) {
      pass(Phase::walk, (sinks + 7) / 8);
      pass(Phase::polish, ids.size());
    }
    for (size_t i = 0; i < countMoves; ++i)
      cout << "move " << moves[i].name << " " << stats[i].tried << " " << stats[i].accepted << " "
           << stats[i].saved.wire << " " << stats[i].saved.vias << "\n";
  }
};
} // namespace
} // namespace brx
void refine(unsigned seed) {
  brx::prepareBoard();
  brx::Population(seed).run();
  brx::repairEndcaps();
  brx::closeWindows();
  brx::exportBoard();
}
