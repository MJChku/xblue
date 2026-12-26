// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/embedding.hpp"
void globalPlan();
int guideRow(int, int, int, int, int), guideCol(int, int, int, int, int);
vector<array<int, 4>> apartRuns(int id, const Net &N, const vector<char> &inTree);
// Set only for the last repair of a net no bridge joins (completeGeometry).
extern bool repairApart;
struct Router {
  Searcher S;

  void commitPath(Net &N, int netId, const Req &r, const vector<int> &plan, const int *t);
  bool commitJogged(Net &N, int netId, const Req &r, const vector<int> &plan);
  void addVia(Net &N, int netId, int kk, int x, int y);

  // ---------------------------------------------------------------- shove
  struct Forbid {
    int L, t, lo, hi;
  };
  static inline bool hitsForbid(const Forbid &f, int L, int t, int lo, int hi) {
    return L == f.L && t == f.t && lo < f.hi + LI[L].S && hi > f.lo - LI[L].S;
  }
  // move segment si of net Bid to a nearby parallel track; its perpendicular neighbours stretch
  int findSeg(int Bid, int L, int t, int lo, int hi);
  bool shoveSeg(int Bid, int si, const Forbid &f, int maxStep, int dirOnly = 0, int depth = 0);
  // Nets with a shoveSeg frame in progress, outermost first. A nested push
  // can reach one of them again while that frame holds indices into its runs.
  vector<int> shoving;
  // push every other-net wire out of the region (L, t, [lo, hi])
  bool clearRegion(int netId, int L, int t, int lo, int hi);
  // open an escape for a pin access point: M2 stub to row r, then M3 room on row r towards one side
  // generic: (x, y) is an access point on layer 0; t0c = its layer-0 track, a = position along layer 0
  bool openEscape(int netId, int x, int y);

  // try to connect term u (cand list) to the tree of net
  struct Tgt {
    long long d;
    int kind; // 0 pin point, 1 segment
    int idx;  // term idx (pin) or seg idx
    int cand;
    int tc;           // target pin candidate
    long long sk = 0; // sort key (distance + pdA * driver path length at the target)
  };
  // Prim-Dijkstra trees: path length from the driver of each tree term / segment end
  bool pdOn = false;
  Tgt lastTgt{};
  static long long plSeg(const Net &N, int si, int x, int y) {
    if (si >= (int)N.plS.size())
      return 0;
    const Seg &s = N.segs[si];
    int q = LI[s.L].vert ? y : x;
    return min(N.plS[si][0] + llabs((long long)q - s.a), N.plS[si][1] + llabs((long long)q - s.b));
  }
  static long long pdSegCost(const Net &N, int si, int x, int y) {
    const Seg &s = N.segs[si];
    int px = LI[s.L].vert ? s.t : min(max(x, s.a), s.b), py = LI[s.L].vert ? min(max(y, s.a), s.b) : s.t;
    return (long long)(pdA * plSeg(N, si, px, py));
  }
  void pdUpdate(Net &N, int bu, size_t nsB);
  void pdStart(Net &N, int s0);

  void makeReq(Net &N, int netId, const Term &T, const Tgt &g, int W, int M, Req &r);
  int cx0 = 0, cy0 = 0, cx1 = INT_MAX, cy1 = INT_MAX; // the net's routing window (tile safety)
  void setWindow(Req &r, int M);
  void commitTerms(Net &N, int netId, Term &T, const Tgt &g);
  // pattern search over plans (forward, and backward for pin targets)
  bool tryPlans(Net &N, int netId, Req &r, int maxPlans, long long bud, int maxK);

  long long spent = 0, spendCap = LLONG_MAX;
  bool inRepair = false;
  // Repair: runs of a component whose terminals are all outside the tree
  // (joinComponents roots the tree at the driver's component). A terminal
  // that attaches to one of them stays apart from the tree.
  vector<array<int, 4>> apart;
  bool isApart(const Seg &s) const {
    return !apart.empty() && binary_search(apart.begin(), apart.end(), array<int, 4>{s.L, s.t, s.a, s.b});
  }
  int rerootTries = 0;
  long long lastBestRem = 0;
  int lsDepth = 0;
  int crStep = 4, crDepthAdd = 0;
  struct PCand {
    long long sc;
    int Ln, e;
  };
  struct PFrame {
    int L, t, A;
    vector<PCand> cands;
    int next = 0;
    bool hasRun = false, hasVia = false;
    Seg run; // the run that led into this frame
    Via via;
  };
  // candidate turns from state (L, t, A)
  int beamW = 3;
  int netTop = 5;
  int curNet = -1;
  void probeCands(int netId, const Req &r0, const Req &wr, const vector<PFrame> &st, int L, int t, int A,
                  int step, vector<PCand> &out);

  // line probe with jogs and a little backtracking (beam 3, bounded expansions)
  bool probe(Net &N, int netId, const Req &r0);

  // push-and-shove a straight corridor (an L between the pin and its nearest tree target) clear
  bool clearCorridor(Net &N, int netId, int u, vector<char> &inTree);

  // connections longer than detF * distance + detAdd are rejected on the first try (detours add R, C
  // and vias on timing paths); only when nothing else connects the pin is the detour taken
  bool detGuard = false, detRejected = false;
  bool connect(Net &N, int netId, int u, vector<char> &inTree, long long &bestD);
  bool connect1(Net &N, int netId, int u, vector<char> &inTree, long long &bestD);
  // ---- bidirectional line search (Mikami-Tabuchi style line probes from both ends)
  struct LLine {
    int L, t, lo, hi, a, par, lev;
  };
  bool lineSearch(Net &N, int netId, const Req &r);
  void undoTo(Net &N, int netId, size_t ns, size_t nv);
  bool twoHop(Net &N, int netId, const Term &T, const Tgt &g);

  // ---- connection-level scheduling (non-repair): one Prim step at a time inside a small window
  void netInit(int netId);
  // pick the next term (Prim) and its window; pu = -1 when the net is finished
  struct Nearest {
    long long distance = LLONG_MAX;
    int candidate = 0, kind = 0, index = 0, contact = 0, x = 0, y = 0;
  };
  struct TwigDistances {
    vector<Nearest> targets;
    size_t segments = 0;
  };
  void netPick(int netId, TwigDistances &, int newPin);
  int netStep(int netId);
  bool filterTg = false;
  void routeNet(int netId, bool repair);
  void releaseNet(int netId);
};

// Span in track pitches bounds the length of a repair, while terminal
// count accounts for the different possible attachments to its tree.
// Charge each terminal 32 pitches of local access search. Search allowances
// are empirical nodes per span unit: 128 for one tree repair, 256 for a
// bridge-assisted repair, 2048 for completion, and 4096 interval crossings
// for the two bridge waves. The floors cover small nets with macro pins.
inline long long repairSpan(const Net &net) {
  return 1 + net.hpwl / min(LI[0].tp, LI[1].tp) + 32LL * net.terms.size();
}
bool joinComponents(int id, bool diagnose);
void completeOpenNets(const vector<int> &order);
void completeGeometry(const vector<int> &order);
