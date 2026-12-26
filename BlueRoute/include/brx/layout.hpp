// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/tech.hpp"
struct Cand {
  int x, y, via; // 0 lands on M1 through VIA12, 2 lands on an M2 pin.
  bool alt = false; // a pin cut (via 0) through the alternative pin cut via (ALT)
};
struct Term {
  vector<Cand> refineAccess;      // legal on-track LEF accesses retained for post-route trials
  vector<Cand> acc;               // pin access candidates (cell pins)
  int ioL = -1, iot = 0, ioa = 0; // IO port: layer, track, along
  bool macroPort = false;
  bool privateLead = false; // ends on a private off-track lead that needs a reserved exit
  bool needsLanding = false; // private macro cut must retain minimum-area metal at the access
  int escapeColumn = -1;
  array<int, 3> macroExit{-1, 0, 0}; // provisional cut beyond an immutable boundary lead
  int chosen = -1;
  vector<array<int, 4>> resv; // soft reservations (L, t, lo, hi) released once the term is connected
  int defConnection = -1; // original DEF connection ordinal, retained when a terminal moves
};
struct Seg {
  int L, t, a, b;
};
// A wrong-way jog on routing layer L at along a, from track t1 to t2 (t1 <
// t2, construction units). Its metal is a wire of the layer's width
// (rule::jogWidth) across every track t1..t2; on each crossed track it
// occupies what a bare via landing would, the via-pad length LI[L].pad on
// each side of a, which the runs it joins reach anyway. It joins the runs
// of the net that cover along a on t1 and t2.
struct Jog {
  int L, a, t1, t2;
};
enum class ViaForm { standard, enclosedM4, leftM6, rightM6, alternatePin };
struct Via {
  int k, x, y;
  ViaForm form = ViaForm::standard;
};
struct Net {
  string name;
  vector<Term> terms;
  int routingTop = defaultRoutingTop; // below a FLUSH cut, whose default via fails its landing rule
  int drv = -1;       // driving term (cell output / input port)
  bool pd = false;    // Prim-Dijkstra tree (path lengths from the driver below)
  vector<long long> plT;
  vector<array<long long, 2>> plS;
  int bx0, by0, bx1, by1;
  long long hpwl;
  // route
  vector<Seg> segs;
  vector<Via> vias;
  vector<Jog> wjogs;     // routed wrong-way jogs
  vector<size_t> wjogAt; // construction: the segment count before each jog's run
  vector<Seg> accessLandings; // fitted pads held apart from the signal tree during attachment
  vector<Seg> leads; // immutable macro boundary wires, stored as actual centerlines
  vector<Via> leadCuts;
  // Wrong-way wires (layer, x1, y1, x2, y2) in routing-axes DBU: jogs from
  // off-track pin cuts to their lead on the nearest track.
  vector<array<int, 5>> jogs;
  vector<pair<int, Cand>> additionalAccess; // multiple legal contacts to a connected LEF terminal
  int opens = 0;
  vector<char> inTree;
  vector<char> failedT;
  vector<array<int, 4>> haloIv;                 // halo intervals claimed (L, t, lo, hi)
  // An NDR net's soft halos: beside its cut landings inside its pin-access
  // tapers, lifted like coupling halos when another net's terminal needs them.
  vector<array<int, 4>> taperHaloIv;
  bool halo = false, crit = false, ndr = false; // ndr: CTS net with a double-spacing NONDEFAULTRULE
  size_t haloN = 0;                             // segments already surrounded by a halo
  int pu = -1, pw[4] = {0, 0, 0, 0}; // pending connection (term, window) for connection-level scheduling
};
inline vector<Net> NETS;
// Pads sticking out of a pin onto a track no in-pin cut reaches, by net and
// terminal (rarely used: kept out of Term).
inline vector<vector<vector<Cand>>> SPARES;
inline const vector<Cand> &spareAccess(int net, int term) {
  static const vector<Cand> none;
  return net < int(SPARES.size()) && term < int(SPARES[net].size()) ? SPARES[net][term] : none;
}

// Routed pin cuts (layer-0 cuts) take the form of the access they serve:
// the alternative pin cut via where one of the net's terminals offers its
// position through it. Access positions of a terminal are distinct, so the
// position names the form.
inline void applyPinCutForms(const Net &n, vector<Via> &cuts) {
  if (!alternatePinAccess())
    return;
  vector<pair<int, int>> alternate;
  // The net's spares, when it is one of NETS.
  std::less<const Net *> before;
  bool board = !NETS.empty() && !before(&n, NETS.data()) && before(&n, NETS.data() + NETS.size());
  int id = board ? int(&n - NETS.data()) : -1;
  static const vector<Cand> none;
  for (size_t u = 0; u < n.terms.size(); ++u)
    for (const auto *list : {&n.terms[u].acc, &n.terms[u].refineAccess, board ? &spareAccess(id, int(u)) : &none})
      for (auto a : *list)
        if (a.alt)
          alternate.emplace_back(a.x, a.y);
  if (alternate.empty())
    return;
  sort(alternate.begin(), alternate.end());
  for (auto &v : cuts)
    if (v.k == 0 && v.form == ViaForm::standard && binary_search(alternate.begin(), alternate.end(), pair{v.x, v.y}))
      v.form = ViaForm::alternatePin;
}

inline int termX(const Term &t, int c) {
  if (t.ioL >= 0)
    return LI[t.ioL].vert ? t.iot : t.ioa;
  return t.acc[c].x;
}
inline int termY(const Term &t, int c) {
  if (t.ioL >= 0)
    return LI[t.ioL].vert ? t.ioa : t.iot;
  return t.acc[c].y;
}
inline int ncand(const Term &t) { return t.ioL >= 0 ? 1 : (int)t.acc.size(); }
// The tracks a jog crosses, t1 and t2 included.
template <class F> inline void jogTracks(const Jog &j, F f) {
  for (int t = j.t1; onTrack(j.L, t) && t <= j.t2; t = trackStep(j.L, t, 1))
    f(t);
}
inline bool runAt(const Seg &s, int L, int t, int a) { return s.L == L && s.t == t && s.a <= a && a <= s.b; }
// Jog metal on the crossed tracks that no run of `runs` covers (pad
// intervals around the jog's along coordinate).
template <class F> inline void jogPads(const vector<Seg> &runs, const vector<Jog> &jogs, F f) {
  for (const Jog &j : jogs)
    jogTracks(j, [&](int t) {
      for (const Seg &s : runs)
        if (runAt(s, j.L, t, j.a))
          return;
      f(j.L, t, j.a - LI[j.L].pad, j.a + LI[j.L].pad);
    });
}
// The jog wires of one net as metal: between every two neighbouring tracks
// a jog crosses, the jogs crossing that strip lie side by side along the
// track, each the jog width wide. Where they touch they are one shape, which
// must stay narrower than wide metal (rule::wideMetal, the PRL table's first
// wider row), however many jogs chain up; where they do not, the slot
// between them must keep the layer's parallel spacing. (Pad reservations
// are the router's conservative model for other nets; this is the metal.)
// Only the strips that jogs from index `from` on cross are checked.
inline bool jogWiresClear(const vector<Jog> &jogs, size_t from = 0) {
  if (jogs.size() < 2 || from >= jogs.size())
    return true;
  std::map<pair<int, int>, vector<pair<int, int>>> strips; // (layer, lower track) -> along intervals
  std::set<pair<int, int>> touched;
  for (size_t i = 0; i < jogs.size(); ++i) {
    const Jog &j = jogs[i];
    int h = rule::jogWidth[j.L] * KS / 2;
    for (int t = j.t1; onTrack(j.L, t) && t < j.t2; t = trackStep(j.L, t, 1)) {
      strips[{j.L, t}].push_back({j.a - h, j.a + h});
      if (i >= from)
        touched.insert({j.L, t});
    }
  }
  for (auto &[key, v] : strips) {
    if (v.size() < 2 || !touched.count(key))
      continue;
    int l = key.first, wide = rule::wideMetal(l), S = rule::parallelSpacing[l] * KS;
    sort(v.begin(), v.end());
    int lo = v[0].first, hi = v[0].second;
    for (size_t i = 1; i <= v.size(); ++i) {
      if (i < v.size() && v[i].first <= hi) {
        hi = max(hi, v[i].second);
        continue;
      }
      if (wide != INT_MAX && 1LL * (hi - lo) >= 1LL * wide * KS)
        return false;
      if (i == v.size())
        break;
      if (v[i].first - hi < S)
        return false;
      lo = v[i].first, hi = v[i].second;
    }
  }
  return true;
}
// Along-track metal (construction units) of the polygon that jogs join to
// run s on its layer: the joined runs and the jog pads no run covers. -1
// when no jog touches s.
inline long long joggedLength(const vector<Seg> &runs, const vector<Jog> &jogs, const Seg &s) {
  vector<Seg> rs;
  vector<char> jin(jogs.size(), 0);
  auto touches = [&](const Seg &r, const Jog &j) { return runAt(r, j.L, j.t1, j.a) || runAt(r, j.L, j.t2, j.a); };
  bool any = false;
  for (const Jog &j : jogs)
    any |= touches(s, j);
  if (!any)
    return -1;
  vector<char> rin(runs.size(), 0);
  long long total = s.b - s.a + 2LL * LI[s.L].pad;
  vector<Seg> frontier{s};
  for (size_t i = 0; i < runs.size(); ++i)
    if (runs[i].L == s.L && runs[i].t == s.t && runs[i].a == s.a && runs[i].b == s.b)
      rin[i] = 1;
  while (!frontier.empty()) {
    Seg r = frontier.back();
    frontier.pop_back();
    for (size_t k = 0; k < jogs.size(); ++k) {
      if (jin[k] || !touches(r, jogs[k]))
        continue;
      jin[k] = 1;
      const Jog &j = jogs[k];
      jogTracks(j, [&](int t) {
        bool covered = false;
        for (size_t i = 0; i < runs.size(); ++i)
          if (runAt(runs[i], j.L, t, j.a)) {
            covered = true;
            if (!rin[i]) {
              rin[i] = 1;
              total += runs[i].b - runs[i].a + 2LL * LI[j.L].pad;
              frontier.push_back(runs[i]);
            }
          }
        if (!covered && !runAt(s, j.L, t, j.a))
          total += 1LL * rule::jogWidth[j.L] * KS; // the jog's own metal on a crossed track
      });
    }
  }
  return total;
}
