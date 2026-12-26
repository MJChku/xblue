// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "technology.hpp"
#include "brx/physical.hpp"
#include "brx/window_rules.hpp"

// splitV5 on a long M6 run: the nearest 32 M7 columns, then the through-wire
// split, then the remaining columns, nearest first. A riscv32i run offered
// 352 columns, and searching them all first took fitV5Ends 12.5 s.
namespace brx {
// The edits splitV5 proposes, and the one the stub legality check accepts.
static vector<Tree> proposed;
static function<bool(const Tree &)> legal;
bool legalLocalEdit(int id, Patch &edit, bool) {
  proposed.push_back(edit.at(id));
  return legal(proposed.back());
}
vector<Via> blockedLandings(int, const Tree &, const Patch &) { return {}; }
} // namespace brx

using namespace brx;
static int failures = 0;
static void check(bool ok, const char *what) {
  if (!ok) {
    cerr << "FAILED: " << what << "\n";
    ++failures;
  }
}
int main() {
  loadTechnology();
  DIEX = DIEY = 40000 * KS;
  for (int l = 0; l < NL; ++l) {
    TIX[l].assign(DIEX + 1, -1);
    LI[l].tp = rule::pitch[l] * KS;
    for (int tr = 12 * KS; tr < DIEX; tr += LI[l].tp) {
      TIX[l][tr] = TRK[l].size();
      TRK[l].push_back(tr);
    }
    LI[l].tn = TRK[l].size();
    OCC[l].init(l, DIEX);
    CUT[l].init(l);
  }
  // An M6 run across 401 M7 columns with a V5 in its middle.
  int row = TRK[4][TRK[4].size() / 2];
  int a = TRK[5][50], b = TRK[5][450];
  // on the M5 grid, halfway between two M7 columns: the lower is tried first
  int j = lowerTrackIndex(3, TRK[5][250]);
  while ((TRK[3][j] - TRK[5][0]) % LI[5].tp != LI[5].tp / 2)
    ++j;
  int mid = TRK[3][j];
  Net n{};
  n.segs = {{4, row, a, b}};
  n.vias = {{4, row, mid}};
  NETS.push_back(n);
  pinGeometry.resize(1);
  snapshotFixed();
  prepareBoard();
  const Tree original = layouts[0]; // each case starts from it
  // The column an edit splits at: its first M7 return leg; and whether it is
  // a through-wire split, whose kept half ends at the cut.
  auto column = [](const Tree &t) {
    for (auto &s : t.runs)
      if (s.L == 5)
        return s.t;
    return -1;
  };
  auto through = [&](const Tree &t) {
    return any_of(t.runs.begin(), t.runs.end(), [&](Seg s) { return s.L == 4 && (s.b == mid || s.a == mid); });
  };
  vector<int> nearest; // the run's columns, nearest the cut first
  for (int c = trackCeil(5, a); onTrack(5, c) && c <= b; c = trackStep(5, c, 1))
    nearest.push_back(c);
  stable_sort(nearest.begin(), nearest.end(), [&](int p, int q) { return abs(p - mid) < abs(q - mid); });
  auto rank = [&](int c) { return int(find(nearest.begin(), nearest.end(), c) - nearest.begin()); };
  check(mid - nearest[0] == nearest[1] - mid, "the cut is halfway between its two nearest columns");

  // Fast path: every split at a column fails and the first through-wire split
  // is legal. Only the nearest 32 columns are tried before it.
  proposed.clear();
  legal = through;
  check(splitV5(0, {4, row, mid}, 1), "a through-wire split is found");
  int last = 0;
  for (auto &t : proposed)
    if (!through(t))
      last = max(last, rank(column(t)));
  check(last == 31, "only the nearest 32 columns precede the through-wire split");
  check(!proposed.empty() && through(proposed.back()), "the through-wire split is the one accepted");
  cout << "fast path: " << proposed.size() << " legality checks, farthest column rank " << last + 1 << "\n";

  publish({{0, original}});
  // Recovery: only a split at the 42nd nearest column is legal, as on a run
  // whose M7 is blocked near the cut. It is still found, after the
  // through-wire split fails.
  proposed.clear();
  int far = nearest[41];
  legal = [&](const Tree &t) { return !through(t) && column(t) == far; };
  check(splitV5(0, {4, row, mid}, 1), "the 42nd column's split is found");
  check(!proposed.empty() && column(proposed.back()) == far, "the 42nd column's split is the one accepted");
  auto firstThrough = find_if(proposed.begin(), proposed.end(), through);
  check(firstThrough != proposed.end(), "the through-wire split is tried before the farther columns");
  check(all_of(proposed.begin(), firstThrough, [&](const Tree &t) { return rank(column(t)) < 32; }),
        "no farther column before the through-wire split");
  cout << "recovery: " << proposed.size() << " legality checks\n";

  publish({{0, original}});
  // Nothing is legal: every column is tried before giving up.
  proposed.clear();
  legal = [](const Tree &) { return false; };
  check(!splitV5(0, {4, row, mid}, 1), "no split when nothing is legal");
  set<int> tried;
  for (auto &t : proposed)
    if (!through(t))
      tried.insert(column(t));
  check(tried.size() >= nearest.size() - 4, "every column is tried when nothing is legal");
  vector<int> order; // the columns in the order first tried
  for (auto &t : proposed)
    if (!through(t) && find(order.begin(), order.end(), column(t)) == order.end())
      order.push_back(column(t));
  check(is_sorted(order.begin(), order.end(), [&](int p, int q) { return rank(p) < rank(q); }),
        "columns are tried nearest first, the lower first at equal distance");
  cout << "exhausted: " << proposed.size() << " legality checks, " << tried.size() << " of " << nearest.size()
       << " columns\n";
  if (failures)
    return 1;
  cout << "splitV5 tries 32 columns, the through-wire split, then the rest\n";
}
