// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/window_rules.hpp"
#include "brx/nearby.hpp"
#include "brx/closure_region.hpp"

namespace brx {
vector<Tree> layouts;
vector<unsigned> versions;
namespace {
struct FixedMetal {
  int track;
  Iv interval;
};
constexpr int stripes = 64;
struct FixedBins {
  vector<pair<size_t, size_t>> ends;
  vector<Iv> values;
  vector<CutRec> cuts;
};
array<array<FixedBins, stripes>, NLMAX> snapshots;
size_t split(size_t n, int stripe) { return (n * stripe + stripes - 1) / stripes; }
int trackStripe(int l, int track) { return size_t(trackIdx(l, track)) * stripes / OCC[l].tn; }
// Keep nonadjacent cut stripes at least one full cut bucket apart.
int cutStripes(int k) { return min(stripes, max(1, CUT[k].nx / 2)); }
int cutStripe(int k, int x) { return size_t(x >> CUT[k].sh) * cutStripes(k) / CUT[k].nx; }

template <class Metal, class Cut>
void visitTree(const Tree &t, Metal metal, Cut cut) {
  for (auto s : t.runs)
    metal(s.L, s.t, s.a - LI[s.L].pad, s.b + LI[s.L].pad);
  bool sorted = searchByTrack(t.runs);
  auto covered = [&](int l, Via v) {
    return findOnTrack(t.runs, sorted, l, cross(l, v), [&](Seg s) { return coversLanding(s, l, v); }) >= 0;
  };
  for (auto v : t.cuts) {
    for (int l : {v.k - 1, v.k})
      if (l >= 0 && !covered(l, v)) {
        auto [lo, hi] = metalSpan(l, v);
        metal(l, cross(l, v), lo, hi);
      }
    cut(v);
  }
  jogPads(t.runs, t.jogs, metal);
}
void indexTree(int id, const Tree &t, bool add) {
  indexExposed(id, t, add);
  visitTree(t, [&](int l, int tr, int lo, int hi) {
    if (add)
      OCC[l].add(tr, lo, hi, id);
    else
      OCC[l].del(tr, lo, hi, id);
  }, [&](Via v) {
    if (add)
      CUT[v.k].add(v.x, v.y, id);
    else
      CUT[v.k].del(v.x, v.y, id);
  });
}
} // namespace
void treeMetal(const Tree &t, const std::function<void(int, int, int, int)> &metal) {
  visitTree(t, metal, [](Via) {});
}
// f(lo, hi) for the parts of [lo, hi] on (l, tr) outside net id's
// pin-access tapers.
template <class F> void outsideTapers(int id, int l, int tr, int lo, int hi, F f) {
  if (const auto *b = ndrTaper(id, l, tr, lo, hi)) {
    if (lo < b->a0)
      outsideTapers(id, l, tr, lo, b->a0, f);
    if (hi > b->a1)
      outsideTapers(id, l, tr, b->a1, hi, f);
    return;
  }
  f(lo, hi);
}
void claimNdrHalos(int id, bool board) {
  auto &n = NETS[id];
  Tree t;
  if (board)
    t = layouts.at(id);
  else {
    t.runs = mergeRuns(n.segs);
    t.cuts = n.vias;
    t.jogs = n.wjogs;
  }
  const int owner = board ? haloOwner(id) : id;
  vector<array<int, 2>> free;
  auto *into = &n.haloIv;
  auto claim = [&](int l, int track, int lo, int hi) {
    OCC[l].uncovered(track, lo, hi, owner, free);
    for (auto [a, b] : free) {
      OCC[l].add(track, a, b, owner, true, true, into == &n.haloIv);
      into->push_back({l, track, a, b});
    }
  };
  bool reported = false;
  auto halo = [&](int l, int tr, int lo, int hi, int sn) {
    const auto &o = OCC[l];
    auto report = [&](int tj, int margin) {
      if (!reported && into == &n.haloIv && o.foreignMetal(tj, lo - margin, hi + margin, id)) {
        cerr << "[ndr] halo claim: spacing break on " << n.name << " " << LI[l].name << " track "
             << tr / KS << " interval " << lo / KS << ".." << hi / KS << " beside track " << TRK[l][tj] / KS << "\n";
        reported = true;
      }
    };
    report(trackIdx(l, tr), sn);
    if (sn > o.S)
      claim(l, tr, lo - (sn - o.S), hi + (sn - o.S));
    o.ndrNeighbours(trackIdx(l, tr), sn, [&](int tj, int m) {
      report(tj, m);
      int x = max(0, m - o.S);
      claim(l, TRK[l][tj], lo - x, hi + x);
      return true;
    });
  };
  visitTree(t, [&](int l, int tr, int lo0, int hi0) {
    int sn = ndrSpace(id, l);
    if (!sn || !onTrack(l, tr))
      return;
    outsideTapers(id, l, tr, lo0, hi0, [&](int lo, int hi) { halo(l, tr, lo, hi, sn); });
  }, [](Via) {});
  // Cut landings inside the tapers: only the wire there is tapered (DEF
  // TAPER), so the landings of its routing cuts keep the rule where the
  // other nets' own pin access leaves room (soft halos). Pin cuts (k = 0)
  // stand on the pin itself.
  into = &n.taperHaloIv;
  for (auto v : t.cuts)
    for (int l : {v.k - 1, v.k})
      if (v.k >= 1 && l >= 0 && l < NL)
        if (int sn = ndrSpace(id, l); sn && onTrack(l, cross(l, v))) {
          auto [lo, hi] = metalSpan(l, v);
          if (ndrTaper(id, l, cross(l, v), lo, hi))
            halo(l, cross(l, v), lo, hi, sn);
        }
}
int ndrAudit(const char *where, bool board, bool enforce) {
  static const bool detail = getenv("BRX_NDRDBG");
  long long breaks = 0;
  for (size_t id = 0; id < NETS.size(); ++id) {
    if (!hardNdr(int(id)))
      continue;
    const auto &n = NETS[id];
    Tree t;
    if (board)
      t = layouts.at(id);
    else {
      t.runs = mergeRuns(n.segs);
      t.cuts = n.vias;
      t.jogs = n.wjogs;
    }
    visitTree(t, [&](int l, int tr, int lo0, int hi0) {
      int sn = ndrSpace(int(id), l);
      if (!sn || !onTrack(l, tr))
        return;
      outsideTapers(int(id), l, tr, lo0, hi0, [&](int lo, int hi) {
        const auto &o = OCC[l];
        int ti = trackIdx(l, tr);
        auto report = [&](int tj, int m) {
          if (!o.foreignMetal(tj, lo - m, hi + m, int(id)))
            return;
          if (enforce)
            throw runtime_error(string(where) + " NDR spacing break on " + n.name + " " + LI[l].name +
                                " track " + to_string(tr / KS) + " interval " + to_string(lo / KS) + ".." +
                                to_string(hi / KS) + " beside track " + to_string(TRK[l][tj] / KS));
          ++breaks;
          if (detail) {
            cerr << "[ndr] " << where << " " << n.name << " L" << l << " track " << tr / KS << " " << lo / KS << ".."
                 << hi / KS << " beside track " << TRK[l][tj] / KS;
            for (int b = o.bi(lo - m); b <= o.bi(hi + m); b++)
              for (const auto &v : o.bin(tj, b))
                if (v.net != int(id) && !v.halo && v.hi > lo - m && v.lo < hi + m)
                  cerr << " | " << (v.net >= 0 && v.net < int(NETS.size()) ? NETS[v.net].name : to_string(v.net)) << " "
                       << v.lo / KS << ".." << v.hi / KS << (v.physical ? "" : " env");
            cerr << "\n";
          }
        };
        report(ti, max(o.S, sn));
        o.ndrNeighbours(ti, sn, [&](int tj, int m) {
          report(tj, m);
          return true;
        });
      });
    }, [](Via) {});
  }
  cerr << "[ndr] " << where << ": " << breaks << " NDR spacing breaks\n";
  return int(breaks);
}
bool ndrFits(int id, int l, int track, int lo, int hi, const View &view) {
  int sn = ndrSpace(id, l);
  if (!sn || !onTrack(l, track))
    return true;
  const auto &o = OCC[l];
  auto accept = [&](Iv v) { return v.net == id || v.net == fixedOwner(id) || isHalo(v.net) || v.halo; };
  bool ok = true;
  outsideTapers(id, l, track, lo, hi, [&](int a, int b) {
    int m0 = max(o.S, sn);
    ok = ok && allNearby(view, l, track, a - m0 + 1, b + m0 - 1, accept, id) &&
         o.ndrNeighbours(trackIdx(l, track), sn,
                         [&](int tj, int m) { return allNearby(view, l, TRK[l][tj], a - m + 1, b + m - 1, accept, id); });
  });
  return ok;
}
void releaseNdrHalos(int id, int owner) {
  auto &n = NETS[id];
  for (auto *list : {&n.haloIv, &n.taperHaloIv}) {
    for (auto [l, t, lo, hi] : *list)
      OCC[l].del(t, lo, hi, owner);
    list->clear();
  }
}
void reclaimNdrHalos(int id) {
  releaseNdrHalos(id, id);
  claimNdrHalos(id);
}
void prepareNdrTapers() {
  ndrTapers.assign(NETS.size(), {});
  for (size_t id = 0; id < NETS.size(); ++id) {
    if (!hardNdr(int(id)))
      continue;
    for (const auto &term : NETS[id].terms) {
      int l = term.ioL >= 0 ? term.ioL : 0, sn = ndrSpace(int(id), l);
      if (l != 0 || !sn || (term.ioL < 0 && term.acc.empty()))
        continue;
      // Allow the access stub to cross the nearest track and one alternate
      // before it must reach full rule spacing.
      int R = sn + 2 * LI[l].tp;
      TaperBox b{l, term.iot, term.iot, term.ioa, term.ioa};
      if (term.ioL < 0) {
        b = {l, INT_MAX, INT_MIN, INT_MAX, INT_MIN};
        for (const auto &c : term.acc) {
          int tr = LI[l].vert ? c.x : c.y, a = LI[l].vert ? c.y : c.x;
          b = {l, min(b.t0, tr), max(b.t1, tr), min(b.a0, a), max(b.a1, a)};
        }
      }
      ndrTapers[id].push_back({l, b.t0 - R, b.t1 + R, b.a0 - R, b.a1 + R});
    }
  }
}
void snapshotFixed() {
  // Save sorted fixed bins once. The old interval-by-interval replay
  // inserted before equal starts, reversing each such group. Reproduce
  // that order in the snapshot and restore each bin with one copy.
#pragma omp parallel for schedule(dynamic, 1) if (NETS.size() >= 256)
  for (int task = 0; task < NL * stripes; ++task) {
    int l = task / stripes, stripe = task % stripes;
    auto &out = snapshots[l][stripe];
    out.ends.clear();
    out.values.clear();
    out.cuts.clear();
    const auto &o = OCC[l];
    o.bins.visit(split(o.tn, stripe) * o.nb, split(o.tn, stripe + 1) * o.nb, [&](size_t ix, const auto &bin) {
      for (size_t i = 0; i < bin.size();) {
        size_t end = i + 1;
        while (end < bin.size() && bin[end].lo == bin[i].lo)
          ++end;
        for (size_t j = end; j > i;) {
          Iv iv = bin[--j];
          iv.net = fixedOwner(iv.net);
          out.values.push_back(iv);
        }
        i = end;
      }
      out.ends.emplace_back(ix, out.values.size());
    });
    const auto &g = CUT[l];
    int nc = cutStripes(l);
    if (stripe < nc) {
      auto edge = [&](int k) { return (size_t(g.nx) * k + nc - 1) / nc * g.ny; };
      g.cells.visit(edge(stripe), edge(stripe + 1), [&](size_t, const auto &bin) {
        for (auto c : bin) {
          c.net = fixedOwner(c.net);
          out.cuts.push_back(c);
        }
      });
    }
  }
}
void prepareBoard() {
  r2on = false;
  // NDR metal added after its net's release (landings, minimum area, R2
  // fixes) gets its halos before the board takes them.
  if (anyNdr)
    for (size_t id = 0; id < NETS.size(); ++id)
      if (hardNdr(int(id)))
        claimNdrHalos(int(id));
  layouts.resize(NETS.size());
  versions.assign(NETS.size(), 0);
  struct Events {
    array<array<vector<FixedMetal>, stripes>, NLMAX> metal;
    array<array<vector<CutRec>, stripes>, NLMAX> cuts;
    vector<pair<int, Exposed>> exposed;
  };
  const int count = min<int>(omp_get_max_threads(), max<int>(1, NETS.size() / 2048));
  vector<Events> shards(count);
#pragma omp parallel for schedule(static) if(count > 1)
  for (int i = 0; i < count; ++i) {
    auto &events = shards[i];
    for (size_t id = NETS.size() * i / count; id < NETS.size() * (i + 1) / count; ++id) {
      const auto &n = NETS[id];
      auto &t = layouts[id];
      t.runs = mergeRuns(n.segs);
      t.cuts = n.vias;
      t.pins.clear();
      t.jogs = n.wjogs;
      t.pins.reserve(n.terms.size());
      for (const auto &p : n.terms)
        t.pins.push_back(p.ioL < 0 && p.chosen >= 0 ? p.acc.at(p.chosen) : Cand{0, 0, -1});
      for (auto pad : exposedLandings(id, t))
        events.exposed.emplace_back(id, pad);
      visitTree(
          t,
          [&](int l, int tr, int lo, int hi) {
            events.metal[l][trackStripe(l, tr)].push_back({tr, {lo, hi, int(id)}});
          },
          [&](Via v) {
            events.cuts[v.k][cutStripe(v.k, v.x)].push_back({v.x, v.y, int(id)});
            // CUT[k].add would put the landing's reach into OCC[k - 1] and OCC[k],
            // which the replay of other layers owns: record it here, in net order.
            wideLandingTracks(v.k, v.x, v.y, [&](int l, int tr, int lo, int hi) {
              events.metal[l][trackStripe(l, tr)].push_back({tr, {lo, hi, int(id)}});
              return true;
            });
          });
      for (const auto *list : {&n.haloIv, &n.taperHaloIv})
        for (auto h : *list)
          events.metal[h[0]][trackStripe(h[0], h[1])].push_back(
              {h[1], {h[2], h[3], haloOwner(id), true, true, list == &n.haloIv && hardNdr(int(id))}});
    }
  }
#pragma omp parallel for schedule(dynamic, 1) if (count > 1)
  for (int task = 0; task < NL * stripes; ++task) {
    int l = task / stripes, piece = task % stripes;
    auto &o = OCC[l];
    auto &fixed = snapshots[l][piece];
    o.bins.visit(split(o.tn, piece) * o.nb, split(o.tn, piece + 1) * o.nb,
                 [&](size_t ix, const auto &) { o.bins.write(ix).clear(); });
    size_t start = 0;
    for (auto [ix, end] : fixed.ends) {
      o.bins.write(ix).assign(fixed.values.begin() + start, fixed.values.begin() + end);
      start = end;
    }
    for (const auto &shard : shards)
      for (auto [track, iv] : shard.metal[l][piece])
        o.add(track, iv.lo, iv.hi, iv.net, iv.physical, iv.halo, iv.hard);
    auto &g = CUT[l];
    g.cells.visit(split(g.cells.size(), piece), split(g.cells.size(), piece + 1),
                  [&](size_t ix, const auto &) { g.cells.write(ix).clear(); });
    auto &cross = g.crossingCuts;
    fill(cross.begin() + split(cross.size(), piece), cross.begin() + split(cross.size(), piece + 1), 0);
  }
  for (int color = 0; color < 2; ++color) {
#pragma omp parallel for schedule(dynamic, 1) if (count > 1)
    for (int task = 0; task < NL * (stripes / 2); ++task) {
      int l = task / (stripes / 2), piece = 2 * (task % (stripes / 2)) + color;
      if (piece >= cutStripes(l))
        continue;
      auto &g = CUT[l];
      for (auto c : snapshots[l][piece].cuts)
        g.place(c.x, c.y, c.net);
      for (const auto &shard : shards)
        for (auto c : shard.cuts[l][piece])
          g.place(c.x, c.y, c.net);
    }
  }
  for (const auto &events : shards)
    for (auto [id, pad] : events.exposed)
      addExposed(id, pad);
  cerr << "[board] ready for refinement\n";
}
bool movable(int id) {
  if (id < 0 || id >= int(NETS.size()))
    return false;
  const auto &n = NETS[id];
  if (n.crit || n.opens || !n.additionalAccess.empty() || n.terms.size() < 2 || n.terms.size() > 160)
    return false;
  for (const auto &p : n.terms)
    if (p.ioL < 0 && (p.chosen < 0 || p.acc.at(p.chosen).via == 2))
      return false;
  return true;
}
const Tree &View::tree(int id) const {
  if (auto i = candidate.find(id); i != candidate.end())
    return i->second;
  if (auto i = base.find(id); i != base.end())
    return i->second;
  return layouts.at(id);
}
void publish(const Patch &edits) {
  if (auto *changes = ClosureChanges::active) {
    ++changes->generation;
    for (const auto &[id, t] : edits) {
      changes->record(id, layouts[id]);
      changes->record(id, t);
    }
  }
  for (const auto &[id, t] : edits) {
    if (hardNdr(id))
      releaseNdrHalos(id, haloOwner(id));
    indexTree(id, layouts[id], false);
  }
  for (const auto &[id, t] : edits) {
    layouts[id] = t;
    indexTree(id, t, true);
    ++versions[id];
  }
  // An edited NDR net's new metal takes its halos on the board.
  if (anyNdr)
    for (const auto &[id, t] : edits)
      if (hardNdr(id))
        claimNdrHalos(id, true);
}
namespace {
constexpr int bandShift = 3; // eight cut buckets per column band
unsigned band(const CutGrid &g, int x) { return unsigned(x >> g.sh) >> bandShift; }
} // namespace
void boardEdits(const Patch &edits, vector<BoardOp> &ops) {
  auto gather = [&](int id, const Tree &t, bool add) {
    visitTree(t, [&](int l, int tr, int lo, int hi) {
      if (!onTrack(l, tr) && add) {
        fprintf(stderr, "BAD TRACK add L%d t%d [%d,%d] net %d\n", l, tr, lo, hi, id);
        abort();
      }
      ops.push_back({false, add, l, tr, lo, hi, id, onTrack(l, tr) ? unsigned(trackIdx(l, tr)) : ~0u});
    }, [&](Via v) {
      const auto &g = CUT[v.k];
      ops.push_back({true, add, v.k, v.x, v.y, 0, id, band(g, v.x), band(g, v.x + g.D)});
    });
  };
  for (const auto &[id, t] : edits)
    gather(id, layouts[id], false);
  for (const auto &[id, t] : edits)
    gather(id, t, true);
}
// Every metal track and every cut column band has a single owner that
// replays its own edits in the serial order, so each bin, bucket and
// crossing byte ends in the state publish() of each patch in turn leaves.
// Crossing bytes follow in phase 2, from the outcome each bucket owner
// recorded for its deletions in phase 1.
void publishOwned(const vector<Patch *> &patches, const vector<vector<BoardOp> *> &ops, int phase, unsigned T,
                  unsigned me) {
  size_t n = patches.size();
  if (phase == 1) {
    if (me == T - 1)
      for (auto p : patches) {
        if (auto *changes = ClosureChanges::active) {
          ++changes->generation;
          for (const auto &[id, t] : *p) {
            changes->record(id, layouts[id]);
            changes->record(id, t);
          }
        }
        for (const auto &[id, t] : *p)
          indexExposed(id, layouts[id], false);
        for (const auto &[id, t] : *p)
          indexExposed(id, t, true);
      }
    for (size_t i = 0; i < n; ++i)
      for (auto &op : *ops[i]) {
        if (op.slot % T != me || op.slot == ~0u)
          continue;
        if (!op.cut) {
          auto &o = OCC[op.layer];
          if (op.add)
            o.add(op.a, op.b, op.c, op.net);
          else
            o.del(op.a, op.b, op.c, op.net);
          continue;
        }
        auto &g = CUT[op.layer];
        auto &v = g.cells.write(size_t(op.a >> g.sh) * g.ny + (op.b >> g.sh));
        if (op.add) {
          v.push_back({op.a, op.b, op.net, false});
          op.found = true;
          continue;
        }
        op.found = op.present = false;
        for (size_t k = 0; k < v.size(); k++)
          if (v[k].x == op.a && v[k].y == op.b && v[k].net == op.net && !v[k].provisional) {
            v[k] = v.back();
            v.pop_back();
            op.found = true;
            op.present = any_of(v.begin(), v.end(), [&](CutRec r) { return r.x == op.a && r.y == op.b; });
            break;
          }
      }
    return;
  }
  for (size_t i = 0; i < n; ++i)
    for (auto &op : *ops[i])
      if (op.cut && op.found) {
        // Bands the crossing neighborhood touches: slot - 1 .. span.
        bool mine = false;
        for (unsigned b = op.slot ? op.slot - 1 : 0; b <= op.span && !mine; ++b)
          mine = b % T == me;
        auto &g = CUT[op.layer];
        if (mine && !g.crossingCuts.empty())
          g.updateCrossings(op.a, op.b, op.add ? 1 : -1, op.add || op.present,
                            [&](int x) { return band(g, x) % T == me; });
      }
  for (size_t i = me; i < n; i += T)
    for (auto &[id, t] : *patches[i]) {
      layouts[id] = move(t);
      ++versions[id];
    }
}
void exportBoard() {
  for (int id = 0; id < int(NETS.size()); ++id)
    if (versions[id]) {
      auto &n = NETS[id];
      auto &t = layouts[id];
      n.segs = move(t.runs);
      n.vias = move(t.cuts);
      n.wjogs = move(t.jogs);
      for (size_t u = 0; u < n.terms.size(); ++u)
        if (n.terms[u].ioL < 0 && n.terms[u].chosen >= 0)
          n.terms[u].acc.at(n.terms[u].chosen) = t.pins[u];
    }
}
vector<Iv> nearby(const View &v, int l, int track, int low, int high) {
  vector<Iv> found;
  allNearby(v, l, track, low, high, [&](Iv iv) {
    found.push_back(iv);
    return true;
  });
  return found;
}
} // namespace brx
