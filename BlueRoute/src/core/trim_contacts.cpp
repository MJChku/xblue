// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/window_rules.hpp"

namespace brx {
bool trimContacts(int id, Tree &t, int index) {
  auto &s = t.runs[index];
  int lo = INT_MAX, hi = INT_MIN;
  auto touch = [&](int a) {
    lo = min(lo, a);
    hi = max(hi, a);
  };
  for (auto c : t.cuts)
    if ((c.k == s.L || c.k == s.L + 1) && cross(s.L, c) == s.t && contains(s, along(s.L, c)))
      touch(along(s.L, c));
  for (const auto &term : NETS[id].terms)
    if (term.ioL == s.L && term.iot == s.t && contains(s, term.ioa))
      touch(term.ioa);
  for (auto j : t.jogs)
    if (j.L == s.L && (j.t1 == s.t || j.t2 == s.t) && contains(s, j.a))
      touch(j.a);
  if (lo > hi)
    return false;
  s.a = lo;
  s.b = hi;
  return true;
}

} // namespace brx
