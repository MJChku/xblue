// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/physical.hpp"
#include "brx/occupancy.hpp"
#include "brx/io/macro_access.hpp"
#include "brx/pipeline.hpp"
#include <unistd.h>

Emission emission(const Net &N, int id) {
  // merge intervals per (layer, track)
  map<pair<int, int>, vector<pair<int, int>>> byT;
  for (const Seg &s : N.segs)
    byT[{s.L, s.t}].push_back({s.a - LI[s.L].pad, s.b + LI[s.L].pad});
  for (auto s : N.accessLandings)
    byT[{s.L, s.t}].push_back({s.a - LI[s.L].pad, s.b + LI[s.L].pad});
  Emission result;
  for (auto &kv : byT) {
    int L = kv.first.first, t = kv.first.second;
    auto &v = kv.second;
    sort(v.begin(), v.end());
    int S = LI[L].S, ext = LI[L].ext, pad = LI[L].pad;
    size_t i = 0;
    while (i < v.size()) {
      int lo = v[i].first, hi = v[i].second;
      size_t j = i + 1;
      while (j < v.size() && v[j].first < hi + S) {
        hi = max(hi, v[j].second);
        j++;
      }
      i = j;
      if (hi - lo == 2 * pad)
        continue; // a bare via pad
      int a = lo + ext, b = hi - ext;
      // internal (X, Y) -> output (Y/KS, X/KS)
      if (LI[L].vert)
        result.wires.push_back({L, a / KS, t / KS, b / KS, t / KS});
      else
        result.wires.push_back({L, t / KS, a / KS, t / KS, b / KS});
    }
  }
  if (!N.leads.empty()) {
    // Private leads and movable routes can enter the same conductor from
    // opposite sides. Serialize each collinear union once, including the newly
    // fitted macro landing, so extraction sees a single wire. A lead is
    // indexed as the net's own metal, so the fit lets a route of the same net
    // end within the same-track gap S of it without touching. Apply R1 to
    // leads as to routed runs: measure the metal including every via pad on
    // the track and fill a gap shorter than S. Otherwise the lead's line end
    // faces the route's at less than the EOL and end-to-end spacing.
    struct Span {
      int a, b, lo, hi; // centerline and metal extent along the track (nm)
    };
    map<pair<int, int>, vector<Span>> spans;
    for (auto w : result.wires) {
      bool h = LI[w.layer].vert;
      int a = h ? w.x1 : w.y1, b = h ? w.x2 : w.y2, e = LI[w.layer].ext / KS;
      spans[{w.layer, h ? w.y1 : w.x1}].push_back({a, b, a - e, b + e});
    }
    for (auto s : N.leads) {
      int a = s.a / KS, b = s.b / KS, e = LI[s.L].ext / KS, pad = LI[s.L].pad / KS;
      Span span{a, b, a - e, b + e};
      for (auto v : N.leadCuts) {
        int cross = LI[s.L].vert ? v.x : v.y, along = LI[s.L].vert ? v.y : v.x;
        if ((v.k == s.L || v.k - 1 == s.L) && cross == s.t && s.a <= along && along <= s.b) {
          span.lo = min(span.lo, along / KS - pad);
          span.hi = max(span.hi, along / KS + pad);
        }
      }
      spans[{s.L, s.t / KS}].push_back(span);
    }
    result.wires.clear();
    for (auto &[key, ranges] : spans) {
      auto [l, tr] = key;
      int gap = LI[l].S / KS;
      sort(ranges.begin(), ranges.end(), [](const Span &x, const Span &y) { return tie(x.lo, x.a) < tie(y.lo, y.a); });
      for (size_t i = 0; i < ranges.size();) {
        auto [a, b, lo, hi] = ranges[i++];
        while (i < ranges.size() && ranges[i].lo < hi + gap) {
          a = min(a, ranges[i].a);
          b = max(b, ranges[i].b);
          hi = max(hi, ranges[i++].hi);
        }
        result.wires.push_back(LI[l].vert ? Wire{l, a, tr, b, tr} : Wire{l, tr, a, tr, b});
      }
    }
  }
  result.cuts = N.leadCuts;
  result.cuts.insert(result.cuts.end(), N.vias.begin(), N.vias.end());
  applyPinCutForms(N, result.cuts);
  // Routed jogs: one rectangle the jog's width across the tracks.
  // The first patches are jogs. Each keeps the wires that attach it
  // (output axes), whatever fill growth and merging do to its rectangle: a
  // routed jog joins its two tracks at its own coordinate, an off-track pin
  // jog its pin cut and its track contact.
  vector<vector<Wire>> routedAt, pinPieces;
  for (auto j : N.wjogs) {
    int p = rule::jogWidth[j.L] / 2 * KS, e = LI[j.L].ext;
    result.patches.push_back(LI[j.L].vert ? Rectangle{j.L, (j.a - p) / KS, (j.t1 - e) / KS, (j.a + p) / KS, (j.t2 + e) / KS}
                                          : Rectangle{j.L, (j.t1 - e) / KS, (j.a - p) / KS, (j.t2 + e) / KS, (j.a + p) / KS});
    routedAt.push_back({LI[j.L].vert ? Wire{j.L, j.a / KS, j.t1 / KS, j.a / KS, j.t2 / KS}
                                     : Wire{j.L, j.t1 / KS, j.a / KS, j.t2 / KS, j.a / KS}});
    pinPieces.emplace_back();
  }
  // Wrong-way jogs are rectangles; overlapping jog wires of one span form one.
  for (auto [l, x1, y1, x2, y2] : N.jogs) {
    int e = LI[l].ext / KS;
    Rectangle r{l, min(x1, x2) - e, min(y1, y2) - e, max(x1, x2) + e, max(y1, y2) + e};
    Wire piece{l, min(x1, x2), min(y1, y2), max(x1, x2), max(y1, y2)};
    bool merged = false;
    for (size_t i = 0; i < result.patches.size() && !merged; ++i) {
      auto &q = result.patches[i];
      if (q.layer == l && ((q.y1 == r.y1 && q.y2 == r.y2 && q.x1 <= r.x2 && r.x1 <= q.x2) ||
                           (q.x1 == r.x1 && q.x2 == r.x2 && q.y1 <= r.y2 && r.y1 <= q.y2))) {
        q = {l, min(q.x1, r.x1), min(q.y1, r.y1), max(q.x2, r.x2), max(q.y2, r.y2)};
        pinPieces[i].push_back(piece);
        merged = true;
      }
    }
    if (!merged) {
      result.patches.push_back(r);
      routedAt.emplace_back();
      pinPieces.push_back({piece});
    }
  }
  const size_t jogCount = routedAt.size();
  // Metal wider than the wire on a track (cut landings, jogs) leaves a
  // same-net notch between two such bumps on one side unless they keep the
  // layer spacing along the track: fill it across their common width. The
  // fill reaches no farther across than both bumps, which a wire on the
  // next track already clears.
  struct Piece {
    int track, lo, hi, c1, c2; // along the track, and across it
    int patch = -1;            // index in result.patches
    bool wider = false;        // a cut landing whose via reaches farther across on its other layer
  };
  map<int, vector<Piece>> pieces;
  map<int, vector<Rectangle>> metal; // this net's metal per layer
  auto addPiece = [&](Rectangle r, int patch, bool wider) {
    int l = r.layer, half = rule::halfWidth[l];
    bool along = LI[l].vert;
    int lo = along ? r.x1 : r.y1, hi = along ? r.x2 : r.y2, c1 = along ? r.y1 : r.x1, c2 = along ? r.y2 : r.x2;
    metal[l].push_back(r);
    for (int t = trackCeil(l, (c1 + half) * KS); onTrack(l, t) && t <= (c2 - half) * KS; t = trackStep(l, t, 1))
      if (t % KS == 0 && (c1 < t / KS - half || c2 > t / KS + half))
        pieces[l].push_back({t / KS, lo, hi, c1, c2, patch, wider});
  };
  for (auto w : result.wires) {
    int e = LI[w.layer].ext / KS;
    metal[w.layer].push_back({w.layer, min(w.x1, w.x2) - e, min(w.y1, w.y2) - e, max(w.x1, w.x2) + e, max(w.y1, w.y2) + e});
  }
  for (size_t i = 0; i < result.patches.size(); ++i)
    addPiece(result.patches[i], int(i), false);
  // Cell pin shapes on a routing layer wider than the wire (pin pads) are
  // bumps of the net as well: a rectangle across a track, or one that
  // borders the wire's edge on one side of it.
  if (id >= 0 && id < int(pinGeometry.size()))
    for (const auto &p : pinGeometry[id]) {
      int l = p.rect.layer - 1;
      if (l < 0 || l >= NL || N.terms[p.terminal].ioL >= 0)
        continue;
      Rectangle r{l, p.rect.x1, p.rect.y1, p.rect.x2, p.rect.y2};
      addPiece(r, -1, false);
      int half = rule::halfWidth[l];
      bool along = LI[l].vert;
      int lo = along ? r.x1 : r.y1, hi = along ? r.x2 : r.y2, c1 = along ? r.y1 : r.x1, c2 = along ? r.y2 : r.x2;
      if (int t = c1 - half; onTrack(l, t * KS))
        pieces[l].push_back({t, lo, hi, t - half, c2});
      if (int t = c2 + half; onTrack(l, t * KS))
        pieces[l].push_back({t, lo, hi, c1, t + half});
    }
  vector<Rectangle> landings; // standard cut landings, for gaps across the tracks
  for (auto v : result.cuts) {
    // A landing no wider than the wire on its track is no bump.
    if (!rule::anyWideLanding)
      break;
    int x = v.y / KS, y = v.x / KS;
    auto landing = [&](int l, int along, int cross) {
      return LI[l].vert ? Rectangle{l, x - along, y - cross, x + along, y + cross}
                        : Rectangle{l, x - cross, y - along, x + cross, y + along};
    };
    if (v.form == ViaForm::alternatePin)
      addPiece(landing(0, ALT.upperPad, ALT.upperCross), -1, false);
    else if (v.form == ViaForm::standard) {
      int lower = v.k - 1, upper = v.k;
      auto lo = landing(max(lower, 0), rule::lowerPad[v.k], rule::lowerCross[v.k]);
      auto up = landing(upper, rule::upperPad[v.k], rule::upperCross[v.k]);
      // does the landing on the other layer reach beyond this one across it?
      auto wider = [&](Rectangle r, Rectangle o) {
        return LI[r.layer].vert ? o.y1 < r.y1 || o.y2 > r.y2 : o.x1 < r.x1 || o.x2 > r.x2;
      };
      if (lower >= 0 && lower < NL)
        addPiece(lo, -1, upper < NL && wider(lo, up));
      if (upper < NL)
        addPiece(up, -1, lower >= 0 && wider(up, lo));
      if (lower >= 0 && lower < NL)
        landings.push_back(lo);
      if (upper < NL)
        landings.push_back(up);
    }
  }
  // A landing that reaches across toward this net's wire on a neighbouring
  // track leaves a same-net gap narrower than the spacing there: fill it
  // over their common length.
  for (const auto &g : landings) {
    int l = g.layer, half = rule::halfWidth[l], e = LI[l].ext / KS, S = rule::parallelSpacing[l];
    bool across = !LI[l].vert; // gaps across the tracks are in x
    for (const auto &w : result.wires) {
      if (w.layer != l)
        continue;
      bool alongX = w.y1 == w.y2;
      Rectangle r{l, min(w.x1, w.x2) - (alongX ? e : half), min(w.y1, w.y2) - (alongX ? half : e),
                  max(w.x1, w.x2) + (alongX ? e : half), max(w.y1, w.y2) + (alongX ? half : e)};
      int ox = min(g.x2, r.x2) - max(g.x1, r.x1), oy = min(g.y2, r.y2) - max(g.y1, r.y1);
      if (across ? oy <= 0 || -ox <= 0 || -ox >= S : ox <= 0 || -oy <= 0 || -oy >= S)
        continue;
      if (across)
        result.patches.push_back({l, min(g.x2, r.x2), max(g.y1, r.y1), max(g.x1, r.x1), min(g.y2, r.y2)});
      else
        result.patches.push_back({l, max(g.x1, r.x1), min(g.y2, r.y2), min(g.x2, r.x2), max(g.y1, r.y1)});
    }
  }
  // DRT clears a same-net gap only when one shape covers it, so every pair
  // of bumps closer than the spacing gets one fill, across both sides.
  // DRT also checks the die in windows that take every object whose box
  // meets them. A cut is such an object with its landings on both layers,
  // so a window can take a cut whose other landing reaches farther across,
  // and a patch beside it, but not the fill between them. There the patch
  // itself reaches along over the gap instead, if that keeps spacing to
  // other nets and leaves no new gap to this net's metal.
  struct Fill {
    int c1, c2, patch;
  };
  map<tuple<int, int, int, int>, Fill> fills;
  for (auto &[l, list] : pieces) {
    int half = rule::halfWidth[l], room = rule::pitch[l] - 2 * half - rule::parallelSpacing[l];
    for (int side : {-1, 1}) {
      struct Bump {
        int track, lo, hi, reach, patch;
        bool wider;
      };
      vector<Bump> bumps;
      for (auto p : list)
        if (int reach = side < 0 ? p.track - half - p.c1 : p.c2 - p.track - half; reach > 0)
          bumps.push_back({p.track, p.lo, p.hi, reach, p.patch, p.wider});
      sort(bumps.begin(), bumps.end(), [](const Bump &a, const Bump &b) { return tie(a.track, a.lo, a.hi) < tie(b.track, b.lo, b.hi); });
      for (size_t i = 0; i < bumps.size(); ++i)
        for (size_t j = i + 1; j < bumps.size() && bumps[j].track == bumps[i].track &&
                               bumps[j].lo - bumps[i].hi < rule::parallelSpacing[l];
             ++j) {
          auto a = bumps[i], b = bumps[j];
          int gap = b.lo - a.hi, reach = min(a.reach, b.reach);
          if (gap <= 0 || reach > room)
            continue;
          auto [it, fresh] = fills.try_emplace({l, a.track, a.hi, b.lo}, Fill{a.track, a.track, -1});
          auto &f = it->second;
          if (side < 0)
            f.c1 = min(f.c1, a.track - half - reach), f.c2 = max(f.c2, a.track + half);
          else
            f.c1 = min(f.c1, a.track - half), f.c2 = max(f.c2, a.track + half + reach);
          if (f.patch < 0)
            f.patch = a.wider && b.patch >= 0 ? b.patch : b.wider && a.patch >= 0 ? a.patch : -1;
        }
    }
  }
  // Can patch r reach along over lo..hi in place of fill f? It must cover
  // the fill across, other nets' metal on the tracks it nears must keep
  // spacing along them, and this net's metal must touch the added part or
  // keep spacing from it.
  auto reachable = [&](const Rectangle &r, int lo, int hi, const Fill &f) {
    int l = r.layer, half = rule::halfWidth[l], S = rule::parallelSpacing[l];
    bool along = LI[l].vert;
    int c1 = along ? r.y1 : r.x1, c2 = along ? r.y2 : r.x2;
    if (c1 > f.c1 || c2 < f.c2)
      return false;
    // nor may it grow wide enough for a wider spacing row
    int a1 = along ? r.x1 : r.y1, a2 = along ? r.x2 : r.y2;
    int w = min(a2 - a1, c2 - c1), grown = min(max(a2, hi) - min(a1, lo), c2 - c1);
    for (int i = 1; i < rule::prlRows[l]; ++i)
      if (w < grown && w <= rule::prlWidth[l][i] && rule::prlWidth[l][i] <= grown)
        return false;
    Rectangle add = along ? Rectangle{l, lo, c1, hi, c2} : Rectangle{l, c1, lo, c2, hi};
    for (auto m : metal[l]) {
      long long dx = max({0, m.x1 - add.x2, add.x1 - m.x2}), dy = max({0, m.y1 - add.y2, add.y1 - m.y2});
      if (!(dx || dy) || dx * dx + dy * dy >= 1LL * S * S)
        continue;
      // the space between them, unless the patch already covers it
      int x1 = dx ? min(add.x2, m.x2) : max(add.x1, m.x1), x2 = dx ? max(add.x1, m.x1) : min(add.x2, m.x2);
      int y1 = dy ? min(add.y2, m.y2) : max(add.y1, m.y1), y2 = dy ? max(add.y1, m.y1) : min(add.y2, m.y2);
      if (x1 < r.x1 || x2 > r.x2 || y1 < r.y1 || y2 > r.y2)
        return false;
    }
    vector<Iv> near;
    for (int t = trackCeil(l, (c1 - half - S + 1) * KS); onTrack(l, t) && t < (c2 + half + S) * KS; t = trackStep(l, t, 1)) {
      OCC[l].conflicts(t, lo * KS, hi * KS, id, near);
      if (!near.empty())
        return false;
    }
    return true;
  };
  for (auto &[key, f] : fills) {
    auto [l, track, lo, hi] = key;
    bool along = LI[l].vert;
    if (f.patch >= 0 && id >= 0 && reachable(result.patches[f.patch], lo, hi, f)) {
      auto &r = result.patches[f.patch];
      (along ? r.x1 : r.y1) = min(along ? r.x1 : r.y1, lo);
      (along ? r.x2 : r.y2) = max(along ? r.x2 : r.y2, hi);
    } else
      result.patches.push_back(along ? Rectangle{l, lo, f.c1, hi, f.c2} : Rectangle{l, f.c1, lo, f.c2, hi});
  }
  // Jogs carry connectivity, and extraction (OpenROAD RCX) drops RECT
  // patches and joins a wire to a run or via through its end points. So
  // each jog goes out as default-width wires between its own attachment
  // points: a routed jog at its coordinate from track to track; the pieces
  // of one pin jog as one wire through its pin cut (one wire, because
  // parallel wires between the same metal form loops OpenROAD's wire
  // ordering, tmg_conn, can cut apart). A wire must lie inside the jog's
  // rectangle at OpenDB precision; where it would not (a width that is no
  // whole number of DEF units, a cut off the rectangle) the jog stays a
  // RECT only, and the audit refuses a terminal that relies on it. The
  // rectangle stays as area on top unless one wire covers it exactly.
  // Fills only add area to metal they touch and stay rectangles.
  // BRX_RECTJOGS=1 (diagnosis, the writer before 2026-12-25) keeps jogs
  // as rectangles only.
  static const bool rectJogs = [] {
    const char *v = getenv("BRX_RECTJOGS");
    return v && *v && string(v) != "0";
  }();
  vector<Rectangle> kept(result.patches.begin() + jogCount, result.patches.end());
  for (size_t i = 0; i < jogCount; ++i) {
    const auto r = result.patches[i];
    const int l = r.layer, h = rule::halfWidth[l];
    vector<Wire> attach = routedAt[i];
    // pieces of one span: one wire through each pin cut at the span's
    // off-track end (several pins may share the span and its track: each
    // keeps its own pin/track pair; the area is still one rectangle), else
    // through a cut at either end, else the piece itself
    map<array<int, 3>, vector<Wire>> spans; // (along y, span lo, span hi)
    for (auto w : pinPieces[i]) {
      bool y = w.x1 == w.x2;
      spans[{y, y ? w.y1 : w.x1, y ? w.y2 : w.x2}].push_back(w);
    }
    for (auto &[key, list] : spans) {
      auto [y, lo, hi] = key;
      int c1 = INT_MAX, c2 = INT_MIN;
      for (auto w : list)
        c1 = min(c1, y ? w.x1 : w.y1), c2 = max(c2, y ? w.x1 : w.y1);
      auto through = [&](int across) { return y ? Wire{l, across, lo, across, hi} : Wire{l, lo, across, hi, across}; };
      set<int> pinCuts;
      int anyCut = INT_MIN;
      for (auto v : result.cuts) {
        int cx = v.y / KS, cy = v.x / KS, along = y ? cy : cx, across = y ? cx : cy;
        if (!(v.k == l || v.k - 1 == l) || (along != lo && along != hi) || across < c1 || across > c2)
          continue;
        if (!onTrack(l, along * KS))
          pinCuts.insert(across);
        else if (anyCut == INT_MIN)
          anyCut = across;
      }
      if (!pinCuts.empty())
        for (int across : pinCuts)
          attach.push_back(through(across));
      else
        attach.push_back(anyCut != INT_MIN ? through(anyCut) : list.front());
    }
    bool covered = false;
    vector<Wire> out;
    for (auto w : attach) {
      // OpenDB: centre s c, half-width dbWidth/2; inside the rectangle and nonempty
      bool inside = rule::exactWidth[l] && (w.x1 != w.x2 || w.y1 != w.y2) && w.x1 - h >= r.x1 && w.x2 + h <= r.x2 &&
                    w.y1 - h >= r.y1 && w.y2 + h <= r.y2;
      if (!inside || rectJogs)
        continue;
      out.push_back(w);
      covered |= w.x1 - h == r.x1 && w.x2 + h == r.x2 && w.y1 - h == r.y1 && w.y2 + h == r.y2;
    }
    if (out.size() != attach.size() || rectJogs)
      out.clear(); // a jog is written whole or not at all
    result.jogWires.insert(result.jogWires.end(), out.begin(), out.end());
    if (out.empty() || !covered)
      kept.push_back(r);
  }
  result.patches = move(kept);
  return result;
}

static string defRoute(int id, const brx::io::Document &doc) {
  string out;
  char buf[256];
  bool first = true;
  auto item = [&](const char *txt) {
    out += first ? "\n  + ROUTED " : "\n    NEW ";
    out += txt;
    first = false;
  };
  const auto geom = emission(NETS[id], id);
  // A wire may traverse several same-net M2 terminals. Extraction assigns
  // terminals to path vertices, so give every direct contact its own vertex.
  map<int, set<int>> contacts;
  for (const auto &pin : pinGeometry[id]) {
    const auto &r = pin.rect;
    if (r.layer != 1)
      continue;
    for (int row = trackCeil(0, r.y1 * KS); onTrack(0, row) && row <= r.y2 * KS;
         row = trackStep(0, row, 1))
      contacts[row / KS].insert(r.x1 + (r.x2 - r.x1) / 2);
  }
  // Points return to DEF axes when routing ran transposed.
  auto point = [](int x, int y) { return TRANSPOSED ? pair{y, x} : pair{x, y}; };
  // Wire ends extend outward to the manufacturing grid (tracks and cuts are on it).
  auto down = [](int v) { return GRID > 1 ? int(floor(double(v) / GRID)) * GRID : v; };
  auto up = [](int v) { return GRID > 1 ? int(ceil(double(v) / GRID)) * GRID : v; };
  for (auto w : geom.wires) {
    if (GRID == 1) {
    } else if (w.x1 == w.x2) {
      tie(w.y1, w.y2) = pair{down(min(w.y1, w.y2)), up(max(w.y1, w.y2))};
    } else if (w.y1 == w.y2) {
      tie(w.x1, w.x2) = pair{down(min(w.x1, w.x2)), up(max(w.x1, w.x2))};
    }
    // An NDR net's layer-0 wire inside a pin-access taper keeps the default
    // rule: those pieces are written TAPER (DEF semantics).
    bool vert = LI[w.layer].vert;
    int track = vert ? w.y1 : w.x1, a1 = vert ? min(w.x1, w.x2) : min(w.y1, w.y2),
        a2 = vert ? max(w.x1, w.x2) : max(w.y1, w.y2);
    vector<array<int, 3>> pieces{{a1, a2, 0}};
    if (id < int(ndrTapers.size()) && (w.x1 == w.x2) != (w.y1 == w.y2))
      for (const auto &b : ndrTapers[id]) {
        if (b.L != w.layer || b.t0 > track * KS || track * KS > b.t1)
          continue;
        // The rule's pieces end half a width short of the box, so that
        // their metal (with its end extension) stays outside it; the TAPER
        // piece reaches that far out, where the rule is kept anyway.
        int ext = rule::halfWidth[w.layer];
        int lo = int(floor(double(b.a0) / KS)) - ext, hi = int(ceil(double(b.a1) / KS)) + ext;
        lo = GRID > 1 ? int(floor(double(lo) / GRID)) * GRID : lo;
        hi = GRID > 1 ? int(ceil(double(hi) / GRID)) * GRID : hi;
        vector<array<int, 3>> next;
        for (auto [p, q, taper] : pieces) {
          if (taper || q <= lo || p >= hi) {
            next.push_back({p, q, taper});
            continue;
          }
          if (p < lo)
            next.push_back({p, lo, 0});
          next.push_back({max(p, lo), min(q, hi), 1});
          if (q > hi)
            next.push_back({hi, q, 0});
        }
        pieces.swap(next);
      }
    for (auto [p, q, taper] : pieces) {
      Wire piece = w;
      if (pieces.size() > 1) {
        if (vert)
          piece.x1 = p, piece.x2 = q;
        else
          piece.y1 = p, piece.y2 = q;
      }
      auto [x1, y1] = point(piece.x1, piece.y1);
      snprintf(buf, sizeof buf, "%s%s ( %d %d )", LI[w.layer].name.c_str(), taper ? " TAPER" : "", x1, y1);
      item(buf);
      auto points = contacts.find(piece.y1);
      if (!w.layer && points != contacts.end())
        for (auto x = points->second.upper_bound(piece.x1); x != points->second.end() && *x < piece.x2; ++x) {
          auto [px, py] = point(*x, piece.y1);
          snprintf(buf, sizeof buf, " ( %d %d )", px, py);
          out += buf;
        }
      auto [x2, y2] = point(piece.x2, piece.y2);
      snprintf(buf, sizeof buf, " ( %d %d )", x2, y2);
      out += buf;
    }
  }
  for (auto w : geom.jogWires) {
    auto [x1, y1] = point(w.x1, w.y1);
    auto [x2, y2] = point(w.x2, w.y2);
    snprintf(buf, sizeof buf, "%s ( %d %d ) ( %d %d )", LI[w.layer].name.c_str(), x1, y1, x2, y2);
    item(buf);
  }
  for (auto r : geom.patches) {
    int cx = r.x1 + (r.x2 - r.x1) / 2, cy = r.y1 + (r.y2 - r.y1) / 2;
    auto [x, y] = point(cx, cy);
    auto [dx1, dy1] = point(r.x1 - cx, r.y1 - cy);
    auto [dx2, dy2] = point(r.x2 - cx, r.y2 - cy);
    snprintf(buf, sizeof buf, "%s ( %d %d ) RECT ( %d %d %d %d )", LI[r.layer].name.c_str(), x, y, dx1, dy1, dx2, dy2);
    item(buf);
  }
  for (auto v : geom.cuts) {
    auto [x, y] = point(v.y / KS, v.x / KS);
    snprintf(buf, sizeof buf, "%s ( %d %d ) %s", CI[v.k].bot.c_str(), x, y,
             v.form == ViaForm::standard ? CI[v.k].name.c_str() : doc.viaNames.at(int(v.form)).c_str());
    item(buf);
  }
  return out;
}
void writeDef(brx::io::Document &doc, const string &outDef) {
  double t0 = now();
  brx::io::declareUsedVias(doc);
  if (doc.ends.size() != NETS.size())
    throw runtime_error("DEF net count mismatch");
  // Nets serialize independently; concatenation keeps the original order.
  vector<string> routes(NETS.size());
#pragma omp parallel for schedule(dynamic, 256)
  for (size_t i = 0; i < NETS.size(); ++i)
    routes[i] = defRoute(i, doc);
  size_t total = doc.text.size() + NETS.size();
  for (const auto &r : routes)
    total += r.size();
  string out;
  out.reserve(total);
  size_t cursor = 0;
  for (size_t i = 0; i < NETS.size(); ++i) {
    size_t semi = doc.ends[i];
    out.append(doc.text, cursor, semi - cursor);
    out += routes[i];
    string().swap(routes[i]);
    out += ' ';
    cursor = semi;
  }
  out.append(doc.text, cursor, string::npos);
  string temporary = outDef + ".XXXXXX";
  int fd = mkstemp(temporary.data());
  if (fd < 0)
    throw system_error(errno, generic_category(), outDef);
  FILE *stream = fdopen(fd, "wb");
  if (!stream) {
    int error = errno;
    close(fd);
    unlink(temporary.c_str());
    throw system_error(error, generic_category(), temporary);
  }
  bool complete = fwrite(out.data(), 1, out.size(), stream) == out.size();
  if (fclose(stream) || !complete || rename(temporary.c_str(), outDef.c_str())) {
    int error = errno;
    unlink(temporary.c_str());
    throw system_error(error, generic_category(), outDef);
  }
  cerr << "[time] writeDef " << fixed << setprecision(3) << now() - t0 << " s\n";
}
