// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/io/design.hpp"
#include "brx/physical.hpp"
namespace brx::io {
void installTracks(const Design &);
// With ownTrack set, only that track of the shape's routing layer belongs
// to the owner; the others keep even the owner's own metal spaced from it.
void installFixed(Shape, int owner, bool conservative, int ownTrack = INT_MIN);
void installFixedRun(const CutRun &); // as installFixed(element, -2, true) on each element
// The occupancy installFixed gives a routing-layer shape: every track t
// with c1 - reach < t < c2 + reach holds [a - extra, b + extra] (eighth
// units). l < 0 off the routing layers.
struct FixedSpan {
  int l = -1, c1 = 0, c2 = 0, a = 0, b = 0, reach = 0, extra = 0;
};
FixedSpan fixedSpan(const Shape &, bool conservative);
// A checked fixed rectangle, clearance applied, ready to install.
struct FixedRect {
  // Exclusion: no cut of the layer within (dx, dy) of the rectangle (pin
  // pads, MINIMUMCUT); Cut: a fixed cut; Metal: a routing-layer shape.
  enum Kind : char { Exclusion, Cut, Metal };
  int x1, y1, x2, y2, owner;
  Kind kind;
  signed char layer; // cut or routing layer index
  bool conservative;
  int first = 0, last = 0; // metal: range of track indices touched (trackRange)
  int dx = 0, dy = 0, ownTrack = INT_MIN;
};
// Appends what installFixed would install, in its order.
void prepareFixed(Shape, int owner, bool conservative, vector<FixedRect> &, int ownTrack = INT_MIN);
void trackRange(FixedRect &);
// The same state as installFixed on every rectangle in order, then
// installFixedRun on every run.
void installFixedBatch(const vector<vector<FixedRect>> &, const vector<CutRun> &);
void preventCut(int k, const Shape &, int xReach, int yReach);
optional<Seg> fitMacroLanding(int id, int layer, int track, int along);
void installMacroLanding(int id, Seg);
void toggleLandingClaims(bool install);
void attachMacroLandings();
bool reserveMacroExit(int id, Term &, Via arrival);
// Whether the landing pad (half length `pad`) of a cut at `along` on track
// q of layer l, an exit crossing's approach, faces an off-track lead's tip
// within the convex-corner spacing (padFacesLeadTip), counting the tips
// `low`/`high` of a lead not yet installed.
bool approachDead(int l, int q, int along, int pad, const vector<int> &low = {}, const vector<int> &high = {});
bool macroExitOverlapped(int id, const Term &);
void releaseMacroExit(int id, Term &);
int overlappedMacroExits();
void toggleMacroClaims(bool install);
void reservePorts();
void reserveLeadExits();
vector<Cand> accessPoints(const vector<Shape> &);
// Rectangles of one layer of every owner (net index, or -2 for blockages and
// unconnected pins), in routing axes, with the layer's spacing: a minimum
// and wide-shape rows (width, spacing at the longest run). Cut layers use
// the cut spacing and no rows, and between cuts offset along both axes the
// diagonal cut spacing as well (rule::cutConflict).
class LayerShapes {
public:
  struct Rect {
    int x1, y1, x2, y2, owner;
  };
  LayerShapes(int spacing, int width, vector<pair<int, int>> rows, int diagonal = 0);
  void add(const Shape &, int owner);
  void remove(const Shape &, int owner);
  // Add every rectangle of the chunks (in parallel).
  void addAll(const vector<vector<Rect>> &chunks);
  // Whether a new shape of `net` keeps the spacing to every rectangle of
  // other owners, and to each of its own net that it does not join along
  // a side at least the minimum width long (a notch or a thin waist).
  bool clear(const Shape &, int net) const;

private:
  // Bins are fine (a few layer-0 pitches) along an axis on which the shape
  // spans at most two fine bins, else coarse: class bit 0 = coarse along x,
  // bit 1 = coarse along y. A rail sits in bins fine across it and coarse
  // along it. Every query visits all four classes. The bins are spread
  // over shards by hash, so that they can be filled in parallel.
  struct Key {
    int c, i, j;
    bool operator==(const Key &o) const { return c == o.c && i == o.i && j == o.j; }
  };
  struct KeyHash {
    size_t operator()(const Key &k) const {
      unsigned long long h = (unsigned long long)(unsigned)k.i * 0x9E3779B97F4A7C15ull ^
                             (unsigned long long)(unsigned)k.j * 0xC2B2AE3D27D4EB4Full ^ (unsigned long long)k.c;
      return h ^ (h >> 31);
    }
  };
  static constexpr int SHARDS = 64;
  static int shardOf(const Key &k) { return int(KeyHash()(k) >> 58); }
  using Bins = unordered_map<Key, vector<Rect>, KeyHash>;
  int fine, coarse, spacing, width, reach, diagonal;
  vector<pair<int, int>> rows;
  Bins shards[SHARDS];
  long long count[4] = {0, 0, 0, 0}; // rectangles per class
  int classOf(int x1, int y1, int x2, int y2) const { return ((x2 - x1) >> fine >= 2) | ((y2 - y1) >> fine >= 2) << 1; }
  template <class F> void bins(const Rect &r, F f) const {
    int c = classOf(r.x1, r.y1, r.x2, r.y2), sx = c & 1 ? coarse : fine, sy = c & 2 ? coarse : fine;
    for (int i = r.x1 >> sx; i <= r.x2 >> sx; ++i)
      for (int j = r.y1 >> sy; j <= r.y2 >> sy; ++j)
        f(Key{c, i, j});
  }
  bool spaced(const Shape &, const Rect &) const;
};
// Access points of a pin whose rectangles can enclose no pin cut pad: pads on
// the routing-layer-0 tracks that overlap the pin and stick out of it, least
// protrusion first, kept clear of other owners on the pin layer. The pads
// are added to `pins`.
vector<Cand> protrudingAccess(const vector<Shape> &, int net, LayerShapes &pins, const function<bool(Cand)> &open);
// Pads sticking out of the pin (at a next-layer column or onto another
// layer-0 track) that are not among `acc`, clear of every other owner's
// pin-layer metal; the pins are unchanged.
vector<Cand> spareAccess(const vector<Shape> &, int net, const vector<Cand> &acc, const LayerShapes &pins,
                         const function<bool(Cand)> &open);
// Otherwise a precommitted lead: the pin cut, through either pin via, sits
// with its pad inside the pin or sticking out of it, either on a
// routing-layer-0 track, or stacked under a cut of the next layer on a
// routing-layer-1 track (with a minimum-area lead there), or off the tracks
// with a wrong-way jog on routing layer 0 to a short wire on the nearest one.
struct OffTrackAccess {
  // landing: pin cut landing on layer 0; jog: the jog, or the stacked
  // minimum-area wire on layer 0 (landing1: the stacked cut's lower
  // landing); wire: the track wire on layer 0, or the stacked lead on layer 1.
  // A closed jog lead also has a cut of the next layer (cut1, landing1) at
  // `column` on its track and a lead (lead1) on layer 1.
  Shape landing, jog, wire, cut, cut1, pad, landing1, lead1;
  int cutX, cutY, track, column; // routing axes
  bool alternate;        // through the alternative pin cut via (ALT)
  bool protrudes;        // the pad sticks out of the pin
  bool stacked;
  bool closed; // ends on layer 1 (always when stacked)
};
// Shapes leads must keep clear of: fixed geometry and leads placed so far.
struct Leads {
  LayerShapes pins, metal0, cuts0, metal1, cuts1;
};
// Options clear of the state, on-track first, then stacked, then the
// shortest jog, pads inside the pin before protruding ones; at most `limit`.
// The lead of a lone terminal, which is never routed, carries the minimum
// area itself.
vector<OffTrackAccess> offTrackOptions(const vector<Shape> &, int net, const Leads &, size_t limit, bool lone);
bool fits(const OffTrackAccess &, int net, const Leads &, const LayerShapes *avoid);
// Add (or remove) the option's metal, cuts and protruding pad.
void placeLead(const OffTrackAccess &, int net, Leads &, bool add);
} // namespace brx::io
