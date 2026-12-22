// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/polygon_fit.hpp"

namespace brx {
// Report the actual wire bounds on both sides of an unresolved witness.
// Painted exclusion envelopes still block same-track routing, but have no
// line ends, so distinguish them from conductors in the diagnostic.
void describeWitness(int id, Witness w, const View &view) {
  int layer = w.layer;
  int reach = 2 * max(asap7::pitchNm[layer], asap7::cornerNm[layer]);
  for (int d : {-1, 0, 1}) {
    int track = w.track + d * asap7::pitchNm[layer];
    auto neighbors = nearby(view, layer, track * KS, (w.along - reach) * KS, (w.along + reach) * KS);
    sort(neighbors.begin(), neighbors.end(),
         [](Iv a, Iv b) { return tie(a.lo, a.hi, a.net) < tie(b.lo, b.hi, b.net); });
    for (const auto &iv : neighbors) {
      if (isHalo(iv.net))
        continue;
      int owner = iv.net < -2 ? -3 - iv.net : iv.net;
      string name = owner >= 0 ? NETS[owner].name : "blockage";
      cerr << "[neighbor] M" << layer + 2 << " track " << track << " along " << iv.lo / KS << ".."
           << iv.hi / KS << " " << (iv.physical ? "metal " : "exclusion ") << name << "\n";
    }
  }
  for (int owner : set<int>{id, w.neighbor}) {
    if (owner < 0)
      continue;
    const auto &tree = layouts[owner];
    Patch shadow{{owner, tree}}, empty;
    View current{empty, shadow};
    auto pos = crossing(0, layer, w.track * KS, w.along * KS);
    cerr << "[tree] " << NETS[owner].name << " terms " << tree.pins.size() << " cuts " << tree.cuts.size()
         << " current cuts legal " << cleanCuts(owner, tree, current) << " route top M"
         << NETS[owner].routingTop + 2 << "\n";
    for (Via cut : tree.cuts)
      if (abs(cut.x - pos.x) + abs(cut.y - pos.y) <= 3 * reach * KS)
        cerr << "[contact] " << NETS[owner].name << " V" << cut.k + 1 << " " << cut.y / KS << " "
             << cut.x / KS << "\n";
    for (auto p : exposedLandings(owner, tree))
      if (p.layer == layer && abs(p.track - w.track) <= asap7::pitchNm[layer] && p.low <= w.along + reach &&
          w.along - reach <= p.high)
        cerr << "[landing] " << NETS[owner].name << " M" << layer + 2 << " track " << p.track << " along "
             << p.low << ".." << p.high << " inward " << p.inward << "\n";
  }
}
} // namespace brx
