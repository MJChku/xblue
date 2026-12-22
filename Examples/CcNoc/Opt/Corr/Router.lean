-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import XBlue.Lower.FastEq
import Examples.CcNoc.tests.RouterTest
import Examples.CcNoc.Opt.RouterOpt

/-!
# Router: the optimized module against the lowered one (package O2, in progress)

`router_equiv` is not proved yet (see `XBlue/PROOF-TODO.md`, "O2 status"). What is
established here is the reduction of the statement to the fast lowering, which the
kernel can evaluate, and the measurements that justify the plan.
-/

namespace XBlue.Examples.CcNoc.Opt.Corr

open XBlue.Examples.CcNoc

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- `router_equiv` can be proved about `lowerFast` (`lowerFast_eq`). -/
theorem router_equiv_of_fast
    (h : VB.Mealy.Equiv (XBlue.Lower.lowerFast mkRouterTest.design "mkRouter").flatDen
      XBlue.Examples.CcNoc.Opt.RouterOpt.source.flatDen) :
    VB.Mealy.Equiv (XBlue.Lower.lower mkRouterTest.design "mkRouter").flatDen
      XBlue.Examples.CcNoc.Opt.RouterOpt.source.flatDen := by
  rw [← XBlue.Lower.lowerFast_eq]; exact h

/-- The kernel evaluates the fast lowering of the router (about 5 s). -/
example : (XBlue.Lower.lowerFast mkRouterTest.design "mkRouter").comb.size = 336 := by
  decide +kernel

example : (XBlue.Lower.lowerFast mkRouterTest.design "mkRouter").vars.size = 416 := by
  decide +kernel

end XBlue.Examples.CcNoc.Opt.Corr
