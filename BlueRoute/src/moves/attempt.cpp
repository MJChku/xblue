// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/moves.hpp"
namespace brx {
namespace {
thread_local bool provenLegal = false;
const bool verifyLegal = getenv("BRX_VERIFY_LEGAL") != nullptr;
bool sameTree(const Tree &x, const Tree &y) {
  if (x.runs.size() != y.runs.size() || x.cuts.size() != y.cuts.size() || x.pins.size() != y.pins.size())
    return false;
  for (size_t k = 0; k < x.runs.size(); ++k)
    if (key(x.runs[k]) != key(y.runs[k]))
      return false;
  for (size_t k = 0; k < x.cuts.size(); ++k)
    if (key(x.cuts[k]) != key(y.cuts[k]) || x.cuts[k].form != y.cuts[k].form)
      return false;
  for (size_t k = 0; k < x.pins.size(); ++k)
    if (!brx::same(x.pins[k], y.pins[k]))
      return false;
  return true;
}
} // namespace
bool samePatch(const Patch &a, const Patch &b) {
  if (a.size() != b.size())
    return false;
  for (auto i = a.begin(), j = b.begin(); i != a.end(); ++i, ++j)
    if (i->first != j->first || !sameTree(i->second, j->second))
      return false;
  return true;
}
void markLegal() { provenLegal = true; }
std::atomic<int> idleExplorers{0};
Patch Move::attempt(const Request &r) const {
  provenLegal = false;
  auto edits = propose(r);
  // A cold step keeps only a strict gain. Every published or private tree is
  // a legalize result, and legalizing such a tree unchanged cannot lower its
  // cost, so an unchanged proposal is rejected without legalizing it.
  if (!r.hot && !edits.empty()) {
    bool all = true;
    for (const auto &[id, t] : edits)
      all &= (versions[id] > 0 || r.view.shadowed(id)) && sameTree(t, r.view.tree(id));
    if (all) {
      if (verifyLegal) {
        auto again = edits;
        Cost gain;
        if (legalize(r.view.base, again))
          for (const auto &[id, t] : again)
            gain = gain + (cost(r.view.tree(id)) - cost(t));
        if (gain.score() > 0) {
          cerr << "[verify] move " << name << " unchanged proposal gains " << gain.score() << "\n";
          abort();
        }
      }
      return {};
    }
  }
  // A move that proved its result is legalize's fixed point skips legalize.
  if (provenLegal && !edits.empty()) {
    provenLegal = false;
    if (verifyLegal) {
      auto again = edits;
      if (!legalize(r.view.base, again) || !samePatch(again, edits)) {
        cerr << "[verify] move " << name << " result is not a legalize fixed point\n";
        abort();
      }
    }
    return edits;
  }
  if (!legalize(r.view.base, edits))
    edits.clear();
  return edits;
}
} // namespace brx
