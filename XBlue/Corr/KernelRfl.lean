-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Lean
open Lean Elab Tactic Meta

/-!
`kernel_rfl`: prove a closed goal `a = b` by `Eq.refl a`, checked by the
kernel only.

`rfl` first asks the elaborator's unifier whether `a` and `b` agree, and on a
large computation (`(Lower.lower d).body = lowered.body`, with `lowered` a
literal of thousands of nodes) that check is far slower than the kernel's
own definitional-equality test, which the declaration then repeats anyway.
`kernel_rfl` skips the unifier: it adds the auxiliary theorem
`a = b := Eq.refl a` with `addDecl`, so the kernel alone decides whether `a`
and `b` are definitionally equal (and rejects the declaration otherwise).
The goal is then closed by that theorem. No axiom is added; the trust is the
kernel's, exactly as for `decide +kernel`.
-/

namespace XBlue.Corr

elab "kernel_rfl" : tactic => withMainContext do
  let goal ← getMainGoal
  let ty ← instantiateMVars (← goal.getType)
  if ty.hasFVar || ty.hasMVar then throwError "kernel_rfl: the goal must be closed"
  let some (α, a, _) := ty.eq? | throwError "kernel_rfl: the goal is not an equality"
  let u ← getLevel α
  let pf := mkApp2 (mkConst ``Eq.refl [u]) α a
  let base := (← Term.getDeclName?).getD ((← getEnv).mainModule ++ `kernel_rfl)
  let name := base ++ `kernel_rfl ++ (← mkFreshId)
  let lps := (collectLevelParams {} ty).params.toList
  addDecl (.thmDecl { name, levelParams := lps, type := ty, value := pf })
  goal.assign (mkConst name (lps.map mkLevelParam))
  replaceMainGoal []

end XBlue.Corr
