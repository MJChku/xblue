// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/layout.hpp"

struct Anchor {
  int terminal; // -1 for an existing conductor
  int layer, track, along;
  Cand access;
};
struct JoiningPath {
  Anchor from, to;
  vector<Seg> runs;
  vector<Via> cuts;
  vector<Jog> jogs;
};
bool intervalBridge(int net, int top, const vector<Anchor> &from, const vector<Anchor> &to, JoiningPath &path,
                    const std::function<bool(JoiningPath &)> &accept = {}, size_t quota = SIZE_MAX,
                    const std::function<bool(Seg)> &passable = {}, bool jogs = false,
                    const array<int, 4> *box = nullptr);

// Work steps (interval crossings; a fit trial counts as many) taken by the
// searches of the net in its last-resort bridging, and their cap.
inline thread_local size_t bridgeSteps = 0, bridgeCap = SIZE_MAX;
inline bool bridgeSpent() { return bridgeSteps > bridgeCap; }
// Whether a wave refuses a crossing whose cut conflicts with the cut that
// entered its interval. Every path through such a crossing fails the
// path's own cut check, yet without the refusal the crossing claims the
// next interval first and every later path through it inherits the
// conflict. Set by joinComponents for its final retry.
inline thread_local bool bridgeEntryCuts = false;

// Try a contact-preserving edit of one M2/M3 crossbar. Commit only if
// its moved end frees the requested M2 stub and the caller joins it.
bool jogFacingEnd(int id, Seg stub, const std::function<bool()> &join);
bool openBridgeEscape(int net, const vector<Anchor> &starts, const function<bool(const Anchor &)> &join);
// The join from one escape that openBridgeEscape opened. Each opened escape
// gets its own crossing quota, scaled with the net's terminal count, so one
// escape cannot use up the net's shared budget before the next is tried.
bool joinOpenedEscape(int net, const Anchor &opened, const vector<Anchor> &to, JoiningPath &path,
                      const std::function<bool(JoiningPath &)> &accept, const std::function<bool(Seg)> &passable,
                      bool jogs = false);
