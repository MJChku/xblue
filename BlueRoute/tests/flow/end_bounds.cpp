// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "../technology.hpp"
#include "brx/end_bounds.hpp"
#include "brx/fixed_tips.hpp"
#include <cassert>
int main() {
  loadTechnology();
  using namespace brx;
  // Two movable ends must share a 43 nm increase in overlap. A third
  // stationary same-track wire limits each end to 22 nm of motion.
  std::vector<EndBound> bounds{{99, 122, 100}, {77, 101, 99}};
  std::vector<EndGap> rules{{1, 0, 44}};
  std::vector<int> point;
  assert(!solveEnds(bounds, rules, 21, point));
  assert(solveEnds(bounds, rules, 22, point));
  assert(point[0] - point[1] >= 44);
  rules.push_back({0, 1, 1});
  assert(!solveEnds(bounds, rules, 22, point));
  recordFixedEnds(2, 120 * KS, 80 * KS, 184 * KS);
  sortFixedEnds();
  assert(fitFixedEnds(2, 120 * KS, 202 * KS, 340 * KS).first == 183 * KS);
  assert(fitFixedEnds(2, 120 * KS, 224 * KS, 340 * KS).first == 224 * KS);
  assert(fitFixedEnds(2, 168 * KS, 202 * KS, 340 * KS).first == 202 * KS);
}
