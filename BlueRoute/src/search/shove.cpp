// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/constructor.hpp"
#include "brx/refinement.hpp"

namespace {
// An IO landing or direct M2 pin is a fixed contact without a routing cut.
int contact(const Term &pin, Seg run) {
  int at = -1;
  if (pin.ioL == run.L && pin.iot == run.t)
    at = pin.ioa;
  if (pin.ioL < 0 && run.L == 0 && pin.chosen >= 0) {
    auto access = pin.acc[pin.chosen];
    if (access.x == run.t)
      at = access.y;
  }
  // A macro exit cut the terminal still holds (released only once the net
  // is joined) is a contact too: it is in no run's cuts.
  if (auto [k, x, y] = pin.macroExit; k >= 0 && (run.L == k || run.L == k - 1)) {
    bool vert = LI[run.L].vert;
    if ((vert ? x : y) == run.t && (vert ? y : x) >= run.a && (vert ? y : x) <= run.b)
      return vert ? y : x;
  }
  return at >= run.a && at <= run.b ? at : -1;
}
// The nested pushes of a shove leave the indices of its own runs valid. A
// stale index would move another run's track (or one past the end) while the
// occupancy and the cuts move to the new track: the run left behind keeps
// its metal without an occupancy entry, and a later wire shorts to it.
void checkFrame(int net, int si, Seg s, const vector<int> &ps, const vector<array<int, 2>> &lifted) {
  const auto &segs = NETS[net].segs;
  bool ok = si >= 0 && si < int(segs.size()) && segs[si].L == s.L && segs[si].t == s.t && segs[si].a == s.a &&
            segs[si].b == s.b;
  for (size_t q = 0; ok && q < ps.size(); ++q)
    ok = ps[q] < int(segs.size()) && segs[ps[q]].L == lifted[q][0] && segs[ps[q]].t == lifted[q][1];
  if (!ok) {
    fprintf(stderr, "brx: shove of %s lost run %d (L%d t%d %d-%d): its runs changed under the shove\n",
            NETS[net].name.c_str(), si, s.L, s.t / KS, s.a / KS, s.b / KS);
    abort();
  }
}
} // namespace
int Router::findSeg(int Bid, int L, int t, int lo, int hi) {
  Net &B = NETS[Bid];
  for (int j = 0; j < (int)B.segs.size(); j++) {
    const Seg &s = B.segs[j];
    if (s.L == L && s.t == t && s.a - LI[L].pad == lo && s.b + LI[L].pad == hi)
      return j;
  }
  return -1;
}

bool Router::shoveSeg(int Bid, int si, const Forbid &f, int maxStep, int dirOnly, int depth) {
  if (overWork())
    return false;
  Net &B = NETS[Bid];
  if (!critShoveOK && B.crit)
    return false; // clock/enable/critical nets are not shoved (until the last repair passes)
  if (Bid < int(frozenNets.size()) && frozenNets[Bid])
    return false; // its halo is lifted: its claims hold only for this geometry
  // A net holding wrong-way jogs moves only runs no jog joins, without
  // merging (its jogs keep the indices of their runs).
  const bool jogged = !B.wjogs.empty();
  auto jogOn = [&](const Seg &q) {
    return any_of(B.wjogs.begin(), B.wjogs.end(),
                  [&](const Jog &j) { return j.L == q.L && q.t >= j.t1 && q.t <= j.t2 && j.a >= q.a && j.a <= q.b; });
  };
  // A push from a nested shove can come back to a net whose outer frame
  // holds indices into its runs (si, ps). That call must not merge: the
  // merge reorders and shortens B.segs, and the outer frame would then move
  // a run it no longer indexes while the occupancy moves with it.
  const bool reentered = find(shoving.begin(), shoving.end(), Bid) != shoving.end();
  shoving.push_back(Bid);
  struct Frame {
    vector<int> &nets;
    ~Frame() { nets.pop_back(); }
  } frame{shoving};
  {
    // collinear own segments overlapping this one (Steiner overlaps): merge them into one first
    bool again = true;
    while (again) {
      again = false;
      Seg &a = B.segs[si];
      int pd = LI[a.L].pad;
      for (int j = 0; j < (int)B.segs.size(); j++) {
        if (j == si)
          continue;
        Seg q = B.segs[j];
        if (q.L != a.L || q.t != a.t || q.a > a.b + 2 * pd || q.b < a.a - 2 * pd)
          continue;
        if (jogged || reentered)
          return false;
        int na = min(a.a, q.a), nb = max(a.b, q.b);
        OCC[a.L].del(a.t, a.a - pd, a.b + pd, Bid);
        OCC[a.L].del(q.t, q.a - pd, q.b + pd, Bid);
        OCC[a.L].add(a.t, na - pd, nb + pd, Bid);
        a.a = na;
        a.b = nb;
        int last = (int)B.segs.size() - 1;
        if (j != last)
          B.segs[j] = B.segs[last];
        if (si == last)
          si = j;
        B.segs.pop_back();

        again = true;
        break;
      }
    }
  }
  Seg s = B.segs[si];
  if (jogged && jogOn(s))
    return false;
  int L = s.L, pad = LI[L].pad;
  bool vert = LI[L].vert;
  vector<int> vs;
  for (int vi = 0; vi < (int)B.vias.size(); vi++) {
    const Via &v = B.vias[vi];
    if (v.k != L && v.k != L + 1)
      continue;
    int cross = vert ? v.x : v.y, al = vert ? v.y : v.x;
    if (cross != s.t || al < s.a || al > s.b)
      continue;
    if (v.k == 0) {
      return false;
    }
    vs.push_back(vi);
  }
  for (const Term &T : B.terms)
    if (contact(T, s) >= 0)
      return false;
  for (int j = 0; j < (int)B.segs.size(); j++)
    if (j != si && B.segs[j].L == L && B.segs[j].t == s.t && B.segs[j].a <= s.b + 2 * pad &&
        B.segs[j].b >= s.a - 2 * pad) {
      return false;
    }
  // perpendicular neighbours
  vector<int> ps;
  for (int vi : vs) {
    const Via &v = B.vias[vi];
    int pl = v.k == L ? L - 1 : L + 1;
    bool pv = LI[pl].vert;
    int pc = pv ? v.x : v.y, pa = pv ? v.y : v.x;
    bool found = false;
    for (int j = 0; j < (int)B.segs.size(); j++) {
      const Seg &p = B.segs[j];
      if (p.L == pl && p.t == pc && p.a <= pa && pa <= p.b) {
        found = true;
        if (find(ps.begin(), ps.end(), j) == ps.end())
          ps.push_back(j);
      }
    }
    if (!found) {
      return false;
    }
  }
  // new extents of the perpendiculars for a given new track tn
  auto pExtent = [&](int j, int tn, int &na, int &nb) {
    const Seg &p = B.segs[j];
    bool pv = LI[p.L].vert;
    na = INT_MAX;
    nb = INT_MIN;
    for (int vi = 0; vi < (int)B.vias.size(); vi++) {
      const Via &v = B.vias[vi];
      if (v.k != p.L && v.k != p.L + 1)
        continue;
      int cross = pv ? v.x : v.y, al = pv ? v.y : v.x;
      if (cross != p.t || al < p.a || al > p.b)
        continue;
      if (find(vs.begin(), vs.end(), vi) != vs.end())
        al = tn;
      na = min(na, al);
      nb = max(nb, al);
    }
    for (const Term &T : B.terms)
      if (int at = contact(T, p); at >= 0) {
        na = min(na, at);
        nb = max(nb, at);
      }
    for (const Jog &g : B.wjogs)
      if (g.L == p.L && p.t >= g.t1 && p.t <= g.t2 && g.a >= p.a && g.a <= p.b) {
        na = min(na, g.a);
        nb = max(nb, g.a);
      }
    // keep contact with own overlapping segments on the same track
    for (int j2 = 0; j2 < (int)B.segs.size(); j2++) {
      if (j2 == j || j2 == si)
        continue;
      const Seg &q = B.segs[j2];
      if (q.L != p.L || q.t != p.t || q.b < p.a || q.a > p.b)
        continue;
      bool isP = find(ps.begin(), ps.end(), j2) != ps.end();
      if (isP)
        continue;
      int c0 = max(p.a, q.a), c1 = min(p.b, q.b);
      na = min(na, c0 > c1 ? c1 : c0);
      nb = max(nb, c0);
      (void)c1;
    }
  };
  // the perpendiculars' layer and track, for checkFrame
  vector<array<int, 2>> lifted;
  for (int j : ps)
    lifted.push_back({B.segs[j].L, B.segs[j].t});
  // lift the old geometry
  OCC[L].del(s.t, s.a - pad, s.b + pad, Bid);
  for (int j : ps) {
    const Seg &p = B.segs[j];
    OCC[p.L].del(p.t, p.a - LI[p.L].pad, p.b + LI[p.L].pad, Bid);
  }
  for (int vi : vs)
    CUT[B.vias[vi].k].del(B.vias[vi].x, B.vias[vi].y, Bid);
  bool done = false;
  for (int st = 1; st <= maxStep && !done; st++)
    for (int sg : {1, -1}) {
      if (dirOnly && sg != dirOnly)
        continue;
      int tn = trackStep(L, s.t, sg * st);
      if (!onTrack(L, tn))
        continue;
      if (hitsForbid(f, L, tn, s.a - pad, s.b + pad))
        continue;
      if (!OCC[L].isFree(tn, s.a - pad, s.b + pad, Bid)) {
        if (depth <= 0)
          continue;
        // push the parallel blockers on tn further out in the same direction
        bool pushed = true;
        Forbid f2{L, tn, s.a - pad, s.b + pad};
        // keep the parent's lifted geometry visible to the nested shoves
        OCC[L].add(s.t, s.a - pad, s.b + pad, Bid);
        for (int j : ps) {
          const Seg &p = B.segs[j];
          OCC[p.L].add(p.t, p.a - LI[p.L].pad, p.b + LI[p.L].pad, Bid);
        }
        for (int vi : vs)
          CUT[B.vias[vi].k].add(B.vias[vi].x, B.vias[vi].y, Bid);
        for (int it = 0; it < 4 && pushed; it++) {
          vector<Iv> cs;
          OCC[L].conflicts(tn, s.a - pad, s.b + pad, Bid, cs);
          if (cs.empty())
            break;
          const Iv iv = cs[0];
          if (iv.net < 0 || iv.net == curNet) {
            pushed = false;
            break;
          }
          int sj = findSeg(iv.net, L, tn, iv.lo, iv.hi);
          if (sj < 0) {
            pushed = false;
            break;
          }
          pushed = shoveSeg(iv.net, sj, f2, maxStep, sg, depth - 1);
        }
        OCC[L].del(s.t, s.a - pad, s.b + pad, Bid);
        for (int j : ps) {
          const Seg &p = B.segs[j];
          OCC[p.L].del(p.t, p.a - LI[p.L].pad, p.b + LI[p.L].pad, Bid);
        }
        for (int vi : vs)
          CUT[B.vias[vi].k].del(B.vias[vi].x, B.vias[vi].y, Bid);
        if (!pushed || !OCC[L].isFree(tn, s.a - pad, s.b + pad, Bid))
          continue;
      }
      bool ok = true;
      vector<array<int, 2>> ext(ps.size());
      for (size_t q = 0; q < ps.size() && ok; q++) {
        int na, nb;
        pExtent(ps[q], tn, na, nb);
        const Seg &p = B.segs[ps[q]];
        if (na > nb) {
          ok = false;
          break;
        }
        ext[q] = {na, nb};
        int pp = LI[p.L].pad;
        if (hitsForbid(f, p.L, p.t, na - pp, nb + pp))
          ok = false;
        else if (!OCC[p.L].isFree(p.t, na - pp, nb + pp, Bid))
          ok = false;
      }
      for (size_t q = 0; q < vs.size() && ok; q++) {
        const Via &v = B.vias[vs[q]];
        int nx = vert ? tn : v.x, ny = vert ? v.y : tn;
        if (CUT[v.k].check(nx, ny, Bid) != 0)
          ok = false;
      }
      if (!ok)
        continue;
      // apply
      checkFrame(Bid, si, s, ps, lifted);
      B.segs[si].t = tn;
      OCC[L].add(tn, s.a - pad, s.b + pad, Bid);
      for (size_t q = 0; q < ps.size(); q++) {
        Seg &p = B.segs[ps[q]];
        p.a = ext[q][0];
        p.b = ext[q][1];
        OCC[p.L].add(p.t, p.a - LI[p.L].pad, p.b + LI[p.L].pad, Bid);
      }
      for (int vi : vs) {
        Via &v = B.vias[vi];
        if (vert)
          v.x = tn;
        else
          v.y = tn;
        CUT[v.k].add(v.x, v.y, Bid);
      }
      // an NDR net's halos follow its metal (the new track kept its rule)
      if (hardNdr(Bid))
        brx::reclaimNdrHalos(Bid);
      done = true;
      break;
    }
  if (!done) {
    OCC[L].add(s.t, s.a - pad, s.b + pad, Bid);
    for (int j : ps) {
      const Seg &p = B.segs[j];
      OCC[p.L].add(p.t, p.a - LI[p.L].pad, p.b + LI[p.L].pad, Bid);
    }
    for (int vi : vs)
      CUT[B.vias[vi].k].add(B.vias[vi].x, B.vias[vi].y, Bid);

    return false;
  }

  return true;
}

bool Router::clearRegion(int netId, int L, int t, int lo, int hi) {
  if ((gWorkCap > 0 && gWork > gWorkCap))
    return false;
  if (!onTrack(L, t))
    return false;
  Forbid f{L, t, lo, hi};
  for (int it = 0; it < 6; it++) {
    vector<Iv> cs;
    OCC[L].conflicts(t, lo, hi, netId, cs);
    if (cs.empty())
      return true;
    const Iv &iv = cs[0];
    if (iv.net < 0)
      return false;
    Net &B = NETS[iv.net];
    int si = -1;
    for (int j = 0; j < (int)B.segs.size(); j++) {
      const Seg &s = B.segs[j];
      if (s.L == L && s.t == t && s.a - LI[L].pad == iv.lo && s.b + LI[L].pad == iv.hi) {
        si = j;
        break;
      }
    }
    if (si < 0) {
      return false; // a pin reservation or an obstacle
    }
    const Seg blocker = B.segs[si];
    bool ok = shoveSeg(iv.net, si, f, crStep, 0, shoveDepth + crDepthAdd);
    if (!ok) {
      // A failed shove may still have merged collinear runs into the blocker,
      // which reorders B.segs (and may drop index si): the blocker is now the
      // run on its track that covers it.
      si = -1;
      for (int j = 0; j < (int)B.segs.size() && si < 0; j++) {
        const Seg &q = B.segs[j];
        if (q.L == L && q.t == t && q.a <= blocker.a && blocker.b <= q.b)
          si = j;
      }
      if (si < 0)
        return false;
      // retract: pull the blocker's end away by shoving the perpendicular wire at that end
      Seg bs = B.segs[si];
      bool above = bs.a > (lo + hi) / 2; // blocker lies beyond the region's upper side
      int endA = above ? bs.a : bs.b;
      int dir = above ? 1 : -1;
      bool vert = LI[L].vert;
      int vx = vert ? t : endA, vy = vert ? endA : t;
      // The blocker lies on L, so the layer test excludes it. A failed shove
      // may merge runs and move the last one into a slot already scanned:
      // then scan again. Each restart follows a merge, so the count shrinks.
      for (int j = 0; j < (int)B.segs.size() && !ok; j++) {
        const Seg &q = B.segs[j];
        if ((q.L != L - 1 && q.L != L + 1) || q.t != endA)
          continue;
        int qa = LI[q.L].vert ? vy : vx;
        if (qa < q.a || qa > q.b)
          continue;
        const size_t count = B.segs.size();
        ok = shoveSeg(iv.net, j, f, crStep, dir, shoveDepth + crDepthAdd);
        if (!ok && B.segs.size() < count)
          j = -1;
      }
    }
    if (!ok)
      return false;
  }
  vector<Iv> cs;
  OCC[L].conflicts(t, lo, hi, netId, cs);
  return cs.empty();
}

bool Router::openEscape(int netId, int x, int y) {
  const int Wd = WDESC;
  int t0c = LI[0].vert ? x : y, a = LI[0].vert ? y : x, P0 = LI[0].pad, P1 = LI[1].pad;
  int rb = trackFloor(1, a);
  for (int dr : {0, 1, -1, 2, -2}) {
    int r = dr == 0 ? (onTrack(1, a) ? a : rb) : trackStep(1, rb, dr);
    if (!onTrack(1, r))
      continue;
    for (int side : {1, -1}) {
      int lo = side > 0 ? t0c - P1 : t0c - P1 - Wd, hi = side > 0 ? t0c + P1 + Wd : t0c + P1;
      // dry run: everything in the way must be a movable wire
      vector<Iv> cs;
      OCC[1].conflicts(r, lo, hi, netId, cs);
      if (r != a)
        OCC[0].conflicts(t0c, min(a, r) - P0, max(a, r) + P0, netId, cs);
      bool movable = true;
      for (auto &iv : cs)
        if (iv.net < 0)
          movable = false;
      if (!movable || cs.size() > 4)
        continue;
      if (r != a && !clearRegion(netId, 0, t0c, min(a, r) - P0, max(a, r) + P0))
        continue;
      if (clearRegion(netId, 1, r, lo, hi))
        return true;
    }
  }
  return false;
}

bool Router::clearCorridor(Net &N, int netId, int u, vector<char> &inTree) {
  if ((gWorkCap > 0 && gWork > gWorkCap))
    return false;
  Term &T = N.terms[u];
  if (T.ioL >= 0)
    return false;
  struct Rg {
    int L, t, lo, hi;
  };
  struct Opt {
    long long d;
    vector<Rg> rg;
  };
  vector<Opt> opts;
  auto addSeg = [](vector<Rg> &rg, int L, int t, int a, int b) {
    if (!onTrack(L, t))
      return false;
    rg.push_back({L, t, min(a, b) - LI[L].pad, max(a, b) + LI[L].pad});
    return true;
  };
  for (int c = 0; c < (int)T.acc.size(); c++) {
    int xs = T.acc[c].x, ys = T.acc[c].y;
    // pin targets
    for (int v = 0; v < (int)N.terms.size(); v++) {
      if (!inTree[v])
        continue;
      const Term &V = N.terms[v];
      if (V.ioL >= 0)
        continue;
      for (int vc = 0; vc < (int)V.acc.size(); vc++) {
        if (V.chosen >= 0 && vc != V.chosen)
          continue;
        int xt = V.acc[vc].x, yt = V.acc[vc].y;
        long long d = llabs(xt - xs) + llabs(yt - ys);
        if (d > 30000)
          continue;
        int rs = trackFloor(1, ys), rt = trackFloor(1, yt);
        for (int r :
             {rs, rt, trackStep(1, rs, 1), trackStep(1, rs, -1), trackStep(1, rt, 1), trackStep(1, rt, -1)}) {
          Opt o{d, {}};
          if (addSeg(o.rg, 0, xs, ys, r) && addSeg(o.rg, 1, r, xs, xt) && addSeg(o.rg, 0, xt, r, yt))
            opts.push_back(o);
        }
      }
    }
    for (const Seg &sg : N.segs) {
      if (sg.a == sg.b)
        continue;
      if (sg.L == 1) { // M3 row: M2 drop at a column inside the span
        int cx = min(max(xs, sg.a), sg.b);
        long long d = llabs(cx - xs) + llabs(sg.t - ys);
        if (d > 30000)
          continue;
        for (int k = 0; k < 4; k++) {
          int col = k / 2 ? trackStep(0, trackFloor(0, cx), k % 2 ? 1 : -1) : trackFloor(0, cx);
          if (col < sg.a || col > sg.b)
            continue;
          int rs = trackFloor(1, ys);
          for (int r : {rs, trackStep(1, rs, 1), trackStep(1, rs, -1)}) {
            Opt o{d, {}};
            if (addSeg(o.rg, 0, xs, ys, r) && addSeg(o.rg, 1, r, xs, col) && addSeg(o.rg, 0, col, r, sg.t))
              opts.push_back(o);
          }
        }
      } else if (sg.L == 0 || sg.L == 2) { // vertical: M3 run at a row inside the span
        int cy = min(max(ys, sg.a), sg.b);
        long long d = llabs(sg.t - xs) + llabs(cy - ys);
        if (d > 30000)
          continue;
        for (int r :
             {trackFloor(1, cy), trackStep(1, trackFloor(1, cy), 1), trackStep(1, trackFloor(1, cy), -1)}) {
          if (r < sg.a || r > sg.b)
            continue;
          Opt o{d, {}};
          if (addSeg(o.rg, 0, xs, ys, r) && addSeg(o.rg, 1, r, xs, sg.t))
            opts.push_back(o);
        }
      }
    }
  }
  stable_sort(opts.begin(), opts.end(), [](const Opt &a, const Opt &b) { return a.d < b.d; });
  int tried = 0;
  for (auto &o : opts) {
    if (tried >= 12)
      break;
    // dry run: every blocker must be a movable wire, and not too many
    vector<Iv> cs;
    for (auto &g : o.rg)
      OCC[g.L].conflicts(g.t, g.lo, g.hi, netId, cs);
    if (cs.empty() || cs.size() > 6)
      continue;
    bool movable = true;
    for (auto &iv : cs)
      if (iv.net < 0)
        movable = false;
    if (!movable)
      continue;
    tried++;
    bool ok = true;
    for (auto &g : o.rg)
      if (!clearRegion(netId, g.L, g.t, g.lo, g.hi)) {
        ok = false;
        break;
      }
    if (!ok)
      continue;
    long long gd;
    if (connect(N, netId, u, inTree, gd))
      return true;
  }
  return false;
}
