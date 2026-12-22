// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/moves.hpp"

namespace brx {
Patch fastExchange(const Request &r) {
  auto a = anchor(r);
  auto hits = otherRuns(r, a, 1);
  if (hits.empty())
    return {};
  return exchangeTracks(r, a, hits[r.pick % hits.size()]);
}
} // namespace brx
