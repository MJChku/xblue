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
};
bool intervalBridge(int net, int top, const vector<Anchor> &from, const vector<Anchor> &to, JoiningPath &path,
                    const std::function<bool(JoiningPath &)> &accept = {}, size_t quota = SIZE_MAX,
                    const std::function<bool(Seg)> &passable = {});

bool openBridgeEscape(int net, const vector<Anchor> &starts, const function<bool(const Anchor &)> &join);
