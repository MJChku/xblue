// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include <algorithm>
#include <array>
#include <climits>
#include <cstdlib>
#include <vector>

// Technology rules of the routing stack, filled from the technology LEF at
// load time (src/io/technology.cpp). Lengths are in DEF database units
// (DBU). Routing layer l = 0 is the lowest routing layer; cut k joins layer
// k - 1 (the pin layer for k = 0) to layer k.
inline constexpr int NLMAX = 16;
// Construction works in transposed axes and eighths of a DBU.
inline constexpr int KS = 8;

namespace rule {
inline int pitch[NLMAX], halfWidth[NLMAX], minLength[NLMAX], minSize[NLMAX];
// OpenDB keeps LEF lengths at DATABASE MICRONS: dbWidth is the default wire
// width there, dbScale OpenDB units per DEF unit. A default wire is exactly
// 2 halfWidth DEF units wide only when exactWidth; otherwise no jog goes out
// as a wire on that layer (it could not stay inside its rectangle).
inline long long dbWidth[NLMAX];
inline double dbScale = 1;
inline bool exactWidth[NLMAX];
// Lateral spacing of two default-width wires, and the same-track end gap.
inline int parallelSpacing[NLMAX], gap[NLMAX], endToEnd[NLMAX];
// LEF58_CORNERSPACING convex-corner spacing (0 when the layer has none).
inline int corner[NLMAX];
// MINENCLOSEDAREA: the routed metal of the layer encloses no area.
inline bool enclosesNoArea[NLMAX];
// Default via of cut k: pad half-length along its lower and upper layer.
inline int lowerPad[NLMAX], upperPad[NLMAX];
// The plain ENCLOSURE rules of cut k, BELOW [0] and ABOVE [1]: overhangs
// (a, b) of the metal past the cut on two opposite sides and on the other
// two, in either orientation. Metal meeting any one rule encloses the cut;
// a cut layer without such rules (ASAP7, Nangate45) constrains nothing here.
inline std::vector<std::array<int, 2>> enclosure[NLMAX][2];
// Whether the metal rectangle (x1, y1)-(x2, y2) around the centred cut of
// half sizes (cx, cy) meets an ENCLOSURE rule of cut k below or above it.
inline bool encloses(int k, bool above, int cx, int cy, int x1, int y1, int x2, int y2) {
  const auto &rules = enclosure[k][above];
  int ox = std::min(-cx - x1, x2 - cx), oy = std::min(-cy - y1, y2 - cy);
  if (rules.empty())
    return ox >= 0 && oy >= 0;
  for (auto [a, b] : rules)
    if ((ox >= a && oy >= b) || (ox >= b && oy >= a))
      return true;
  return false;
}
// Routing layers, and whether layer l's tracks are x coordinates of a cut grid.
inline int layers = 0;
inline bool tracksAlongX[NLMAX];
// Half-width of those landings across their layer; equal to halfWidth when
// the landing is as wide as the wire.
inline int lowerCross[NLMAX], upperCross[NLMAX];
// A landing so wide that a wire on the next track would lack the spacing:
// the centre distance (DBU) below which it blocks a neighbouring track over
// its length, 0 for landings that fit between the tracks.
inline int lowerReach[NLMAX], upperReach[NLMAX];
// Whether a landing of cut layer k reaches the next track on either metal
// (lowerReach or upperReach): only then do wideLandingTracks visit any.
inline bool landingReaches[NLMAX], anyLandingReaches = false;
// Price of a cut of layer k in vias: 1 plus the neighbouring tracks its
// landings block.
inline int viaWeight[NLMAX];
// Wide-shape spacing rows (minimum width, spacing at the longest run length)
// from SPACINGTABLE PARALLELRUNLENGTH and SPACING RANGE. wideTable marks a
// SPACINGTABLE with more than one width row.
inline constexpr int PRLMAX = 16;
inline int prlRows[NLMAX], prlWidth[NLMAX][PRLMAX], prlSpacing[NLMAX][PRLMAX];
inline bool wideTable[NLMAX];
// The first wide row starts within one manufacturing grid of the default
// width: every wider shape is wide. The ASAP7 deck then keeps three default
// widths beside it, more than the LEF row.
inline bool wideAboveDefault[NLMAX];
// LEF58_EOLKEEPOUT: eol width and the side and forward extensions (0 width
// when absent). The side extension is rounded to DBU like the checker does.
inline int keepoutWidth[NLMAX], keepoutSide[NLMAX], keepoutForward[NLMAX];
// LEF58_SPACING ENDOFLINE: eol width and eol spacing (0 when absent).
inline int eolWidth[NLMAX], eolSpace[NLMAX];
// Deck-calibrated minimum parallel run of two wires on adjacent tracks, in
// construction units; 0 when the layer does not carry the rule.
inline int minimumRun[NLMAX];
// Wrong-way jogs (src/io/technology.cpp): allowed on the layer, their width
// along the tracks, and the spacing their edges keep.
inline bool wrongWayJogs[NLMAX];
// Refinement price of one cut in wire DBU: 20/9 routing-layer-0 pitches
// (80 at a 36-unit pitch, where the weight was tuned).
inline int viaCost = 80;
inline int jogWidth[NLMAX], jogGap[NLMAX];
// MINIMUMCUT n WIDTH w (n > 1) by physical layer (0 = pin layer, l + 1 =
// routing layer l): the smallest such w, 0 without the rule. brx places one
// cut per via, so no cut may overlap a fixed shape at least w wide.
inline int minimumCutWidth[NLMAX + 1];
// Cut k in construction axes: width (construction x), height, spacing and the
// spacing of two cuts that are offset in both axes.
inline int cutWidth[NLMAX], cutHeight[NLMAX], cutSpacing[NLMAX], cutDiagonalSpacing[NLMAX];
// SPACING adjacentSpacing ADJACENTCUTS adjacentCount WITHIN adjacentWithin
// (count 0: none), and the spacing without it.
inline int adjacentCount[NLMAX], adjacentWithin[NLMAX], adjacentSpacing[NLMAX], plainCutSpacing[NLMAX];

inline bool facingEnds(int gapValue, int layer) { return gapValue >= 0 && gapValue < corner[layer] * KS; }
inline bool separatedEnds(int gapValue, int l) {
  return gapValue >= std::max({gap[l], endToEnd[l], parallelSpacing[l]});
}
// A landing shorter than the keepout's eol width exposes a short side edge.
// Its forward keepout reaches the next track when the extension exceeds the
// track gap; the side extension widens the region along the track.
inline bool shortSideKeepout(int l, int lo, int hi, int end) {
  return keepoutWidth[l] && keepoutForward[l] > pitch[l] - 2 * halfWidth[l] && hi - lo < keepoutWidth[l] &&
         end > lo - keepoutSide[l] && end < hi + keepoutSide[l];
}
// Side spacing to a fixed shape whose smaller span is given: the PRL row of
// that width at unbounded run length. A layer with a wide-wire table keeps
// at least three default widths beside a shape wider than the default wire
// when every wider shape is wide (wideAboveDefault).
inline int fixedSideSpacing(int layer, int smallerSpan) {
  int width = 2 * halfWidth[layer], spacing = parallelSpacing[layer];
  for (int i = 0; i < prlRows[layer]; ++i)
    if (smallerSpan >= prlWidth[layer][i])
      spacing = std::max(spacing, prlSpacing[layer][i]);
  if (wideAboveDefault[layer] && smallerSpan > width)
    spacing = std::max(spacing, 3 * width);
  return spacing;
}
// The narrowest metal (DBU) a wider spacing row of the PRL table applies to
// (INT_MAX: none).
inline int wideMetal(int layer) {
  int w = INT_MAX;
  for (int i = 0; i < prlRows[layer]; ++i)
    if (prlWidth[layer][i] > 2 * halfWidth[layer])
      w = std::min(w, prlWidth[layer][i]);
  return w;
}
inline int minimumOverlap(int layer) { return minimumRun[layer]; }
inline bool shortOverlap(int l, int a, int b, int c, int d) {
  int overlap = std::min(b, d) - std::max(a, c);
  return overlap > 0 && overlap < minimumOverlap(l);
}
// Whether two cuts of layer k at this centre offset (eighth units) are
// closer than `space` DBU, edge to edge.
inline bool cutsCloser(int k, int dx, int dy, int space) {
  dx = std::max(0, std::abs(dx) - cutWidth[k] * KS);
  dy = std::max(0, std::abs(dy) - cutHeight[k] * KS);
  return 1LL * dx * dx + 1LL * dy * dy < 1LL * space * KS * space * KS;
}
// Routing layers where some cut landing (either via of the pin layer
// included) is wider than the wire, and whether any layer has one. Without
// one, landingConflict and landingNotch never hold and the minimum length
// needs no landing credit. Set with the technology.
inline bool wideLanding[NLMAX], anyWideLanding = false;
// Pin cuts with an ADJACENTCUTS rule count their neighbours.
inline bool countsAdjacentCuts(int k) { return k == 0 && adjacentCount[0] > 0; }
// Cuts of adjacent layers share routing layer min(ka, kb): their landings
// there, when one is wider than the wire, keep the layer spacing across
// neighbouring tracks (on one track occupancy spaces them).
inline bool landingConflict(int ka, int kb, int dx, int dy) {
  int l = std::min(ka, kb);
  if (std::abs(ka - kb) != 1 || l < 0 || l + 1 >= layers)
    return false;
  int p1 = upperPad[l], s1 = upperCross[l], p2 = lowerPad[l + 1], s2 = lowerCross[l + 1];
  int across = std::abs(tracksAlongX[l] ? dx : dy), along = std::abs(tracksAlongX[l] ? dy : dx);
  if (std::max(s1, s2) <= halfWidth[l] || across == 0)
    return false;
  long long ga = std::max(0, along - (p1 + p2) * KS), gc = std::max(0, across - (s1 + s2) * KS),
            space = 1LL * parallelSpacing[l] * KS;
  return ga * ga + gc * gc < space * space;
}
// Two cuts of one net on one track of a routing layer both touch: when a
// landing there is wider than the wire, a gap between the landings shorter
// than the spacing is a notch DRT sees whenever it selects the vias alone.
inline bool landingNotch(int ka, int kb, int dx, int dy) {
  for (int l = std::max(ka, kb) - 1; l <= std::min(ka, kb); ++l) {
    if (l < 0 || l >= layers)
      continue;
    int across = std::abs(tracksAlongX[l] ? dx : dy), along = std::abs(tracksAlongX[l] ? dy : dx);
    int pa = l == ka ? upperPad[ka] : lowerPad[ka], sa = l == ka ? upperCross[ka] : lowerCross[ka];
    int pb = l == kb ? upperPad[kb] : lowerPad[kb], sb = l == kb ? upperCross[kb] : lowerCross[kb];
    if (across != 0 || std::max(sa, sb) <= halfWidth[l])
      continue;
    int gap = along - (pa + pb) * KS;
    if (gap > 0 && gap < parallelSpacing[l] * KS)
      return true;
  }
  return false;
}
// Cut-to-cut spacing alone (no landing wider than the wire anywhere), with
// the layer's sizes and spacings in eighths, for hot loops.
struct CutSpacing {
  int width, height, plain, diagonal;
  bool conflict(int dx, int dy) const {
    bool diag = dx != 0 && dy != 0;
    dx = std::max(0, std::abs(dx) - width);
    dy = std::max(0, std::abs(dy) - height);
    int space = diag ? diagonal : plain;
    return 1LL * dx * dx + 1LL * dy * dy < 1LL * space * space;
  }
};
inline CutSpacing cutSpacingOf(int k) {
  return {cutWidth[k] * KS, cutHeight[k] * KS, cutSpacing[k] * KS, cutDiagonalSpacing[k] * KS};
}
inline bool cutConflict(int k, int dx, int dy) {
  // Landings wider than the wire on neighbouring tracks keep the layer
  // spacing to each other (edge to edge); on one track occupancy spaces them.
  for (int l : {k - 1, k}) {
    if (!anyWideLanding)
      break;
    if (l < 0 || l >= layers)
      continue;
    int pad = l == k ? upperPad[k] : lowerPad[k], span = l == k ? upperCross[k] : lowerCross[k];
    int across = std::abs(tracksAlongX[l] ? dx : dy), along = std::abs(tracksAlongX[l] ? dy : dx);
    if (span <= halfWidth[l] || across == 0)
      continue;
    long long ga = std::max(0, along - 2 * pad * KS), gc = std::max(0, across - 2 * span * KS),
              space = 1LL * parallelSpacing[l] * KS;
    if (ga * ga + gc * gc < space * space)
      return true;
  }
  bool diagonal = dx != 0 && dy != 0;
  dx = std::max(0, std::abs(dx) - cutWidth[k] * KS);
  dy = std::max(0, std::abs(dy) - cutHeight[k] * KS);
  int space = (diagonal ? cutDiagonalSpacing[k] : cutSpacing[k]) * KS;
  return 1LL * dx * dx + 1LL * dy * dy < 1LL * space * space;
}
} // namespace rule
