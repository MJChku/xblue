// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/interval_bridge.hpp"
#include "brx/window_rules.hpp"

namespace brx {
// On a two-terminal branch the offending via may be fixed by both stubs.
// Search alternative legal pin sites against the stationary neighboring nets.
bool reconnectPair(int id, Witness w) {
  const auto &net = NETS[id];
  if (net.terms.size() != 2 || !net.additionalAccess.empty())
    return false;
  vector<Anchor> ends[2];
  for (int u = 0; u < 2; ++u) {
    const auto &term = net.terms[u];
    if (term.ioL >= 0)
      ends[u].push_back({u, term.ioL, term.iot, term.ioa, {0, 0, -1}});
    else
      for (Cand a : term.refineAccess)
        ends[u].push_back({u, 0, a.x, a.y, a});
  }
  static const Patch empty;
  for (auto a : ends[0])
    for (auto b : ends[1]) {
      JoiningPath path;
      auto accept = [&](JoiningPath &candidate) {
        Patch patch;
        auto &t = patch[id];
        t.pins = {a.access, b.access};
        t.runs = candidate.runs;
        t.cuts = candidate.cuts;
        for (auto s : {a, b})
          if (s.access.via == 0)
            t.cuts.push_back({0, s.track, s.along});
        if (!legalLocalEdit(id, patch, false))
          return false;
        View view{empty, patch};
        if (windowErrors(id, t, view).count(w) || physicalErrors(id, t, view).count(w))
          return false;
        publish(patch);
        return true;
      };
      if (intervalBridge(id, net.routingTop, {a}, {b}, path, accept, 4096))
        return true;
    }
  return false;
}
} // namespace brx
