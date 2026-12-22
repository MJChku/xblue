-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import XBlue.Emit

/-!
# E1: the emitted core is the rule design, when the check passes

`Emit.emit` runs `hoistCheck` of the emitted core against `lowerFast d n` and
fails if it does not pass. `lowerShared_correct`: whenever it passes, the core
is equivalent to the rule design. Trusted: that `emit` actually runs the check
(a few lines in `Emit.lean`), the shell and SV printing.
-/

namespace XBlue
namespace Emit

theorem lowerShared_correct {S : Sig} (d : Design S) (moduleName : String)
    (h : Lower.Sched.supported d.sched = true)
    (hc : hoistCheck (Lower.lowerFast d moduleName) (lowerShared d moduleName) = true) :
    VB.Mealy.Equiv (lowerShared d moduleName).flatDen (Lower.ruleMachine d) :=
  (hoistRel_equiv (hoistCheck_sound hc)).trans
    (by rw [Lower.lowerFast_eq]; exact Lower.lower_correct d moduleName h)

end Emit
end XBlue
