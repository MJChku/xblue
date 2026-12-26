// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/constructor.hpp"
#include "brx/interval_bridge.hpp"
#include "brx/physical.hpp"
#include "brx/polygon_fit.hpp"

namespace {
struct Crossbar {
  int owner, first, bar, second;
  array<Via, 2> cuts;
};

// The blocker ends at a V2. Its short M3 crossbar has exactly two V2s,
// one at each end, and both join the ends of M2 runs. A wrong-way M2 jog
// can replace it on the manufacturing grid between M3 tracks.
optional<Crossbar> crossbarAt(int owner, int first, int at) {
  const auto &net = NETS[owner];
  const int track = net.segs[first].t;
  // Three pitches keep this a local pin crossbar: at most two intervening tracks.
  for (int j = 0; j < int(net.segs.size()); ++j) {
    const auto bar = net.segs[j];
    if (bar.L != 1 || bar.t != at || (bar.a != track && bar.b != track) ||
        bar.a == bar.b || bar.b - bar.a > 3 * LI[0].tp)
      continue;
    vector<Via> cuts;
    for (auto v : net.vias)
      if ((v.k == 1 || v.k == 2) && v.y == at && v.x >= bar.a && v.x <= bar.b)
        cuts.push_back(v);
    if (cuts.size() != 2 || cuts[0].k != 1 || cuts[1].k != 1 ||
        min(cuts[0].x, cuts[1].x) != bar.a || max(cuts[0].x, cuts[1].x) != bar.b)
      continue;
    const int otherTrack = bar.a == track ? bar.b : bar.a;
    for (int k = 0; k < int(net.segs.size()); ++k) {
      const auto &s = net.segs[k];
      if (s.L == 0 && s.t == otherTrack && (s.a == at || s.b == at))
        return Crossbar{owner, first, j, k, {cuts[0], cuts[1]}};
    }
  }
  return {};
}

void claimRun(int id, Seg s, bool add) {
  const int pad = LI[s.L].pad;
  if (add)
    OCC[s.L].add(s.t, s.a - pad, s.b + pad, id);
  else
    OCC[s.L].del(s.t, s.a - pad, s.b + pad, id);
}

// Keep the original metal until the trial passes shape and connectivity
// checks. Temporarily publish just the three changed runs and two cuts so
// the pin join reads the same board it would obtain on commit.
bool tryJog(const Crossbar &edit, int turn, const Router::Forbid &keep, const function<bool()> &join) {
  const int id = edit.owner, pad = LI[0].pad;
  auto &net = NETS[id];
  const Seg first = net.segs[edit.first], bar = net.segs[edit.bar], second = net.segs[edit.second];
  auto shift = [&](Seg s) {
    (s.a == bar.t ? s.a : s.b) = turn;
    return s;
  };
  brx::Patch proposal;
  auto &shape = proposal[id];
  shape.runs = {shift(first), shift(second)};
  shape.jogs.push_back({0, turn, bar.a, bar.b});
  static const brx::Patch empty;
  brx::View view{empty, proposal};
  if (any_of(shape.runs.begin(), shape.runs.end(), [&](Seg s) {
        return s.a >= s.b || Router::hitsForbid(keep, 0, s.t, s.a - pad, s.b + pad);
      }) || !brx::jogPadsClear(id, shape, view))
    return false;
  for (auto &s : shape.runs)
    if (!brx::fitPolygon(id, s, view) || !OCC[0].isFree(s.t, s.a - pad, s.b + pad, id) ||
        Router::hitsForbid(keep, 0, s.t, s.a - pad, s.b + pad))
      return false;
  if (!brx::addedWindowErrors(id, shape, view).empty())
    return false;

  Net trial = net;
  trial.segs[edit.first] = shape.runs[0];
  trial.segs[edit.second] = shape.runs[1];
  trial.segs.erase(trial.segs.begin() + edit.bar);
  trial.wjogs.push_back(shape.jogs.front());
  trial.wjogAt.push_back(trial.segs.size() - 1);
  trial.vias.erase(remove_if(trial.vias.begin(), trial.vias.end(), [&](Via v) {
    return v.k == 1 && v.y == bar.t && (v.x == bar.a || v.x == bar.b);
  }), trial.vias.end());
  if (!terminalsJoined(id, trial) || floatingConductors(id, trial))
    return false;

  auto apply = [&](bool forward) {
    for (auto s : {first, bar, second})
      claimRun(id, s, !forward);
    for (auto s : shape.runs)
      claimRun(id, s, forward);
    for (auto v : edit.cuts) {
      if (forward)
        CUT[1].del(v.x, v.y, id);
      else
        CUT[1].add(v.x, v.y, id);
    }
    jogPads(shape.runs, shape.jogs, [&](int l, int t, int lo, int hi) {
      if (forward)
        OCC[l].add(t, lo, hi, id);
      else
        OCC[l].del(t, lo, hi, id);
    });
    swap(net, trial);
  };
  apply(true);
  if (join())
    return true;
  apply(false);
  return false;
}
} // namespace

bool jogFacingEnd(int id, Seg stub, const function<bool()> &join) {
  if (stub.L != 0 || !rule::wrongWayJogs[0])
    return false;
  Router::Forbid keep{0, stub.t, stub.a - LI[0].pad, stub.b + LI[0].pad};
  vector<Iv> hits;
  OCC[0].conflicts(keep.t, keep.lo, keep.hi, id, hits);
  if (hits.size() != 1 || hits.front().net < 0 || hits.front().halo)
    return false;
  const auto hit = hits.front();
  const int owner = hit.net;
  auto &net = NETS[owner];
  if (net.crit || net.ndr || !net.wjogs.empty() || (owner < int(frozenNets.size()) && frozenNets[owner]))
    return false;
  int index = Router().findSeg(owner, 0, stub.t, hit.lo, hit.hi);
  if (index < 0)
    return false;
  auto blocker = net.segs[index];
  bool lowEnd = blocker.a > keep.lo + (keep.hi - keep.lo) / 2;
  int at = lowEnd ? blocker.a : blocker.b;
  auto edit = crossbarAt(owner, index, at);
  if (!edit)
    return false;
  for (int d = GRID * KS; d <= 2 * LI[1].tp; d += GRID * KS) {
    if (tryJog(*edit, at + (lowEnd ? d : -d), keep, [&] {
          return OCC[0].isFree(stub.t, keep.lo, keep.hi, id) && join();
        })) {
      cerr << "[bridge] " << NETS[id].name << " joined after moving the crossbar of " << net.name << "\n";
      return true;
    }
  }
  return false;
}
