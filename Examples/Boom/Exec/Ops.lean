-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.Boom.FPU.Prims
open XBlue

/-
  Operators the XBlue front end does not spell, as Lean functions on rule
  expressions (a call `f(x)` to an undeclared name is a Lean call). The
  common ones (`orR`, `andR`, `sra`, `slt`, `mulWide`, …) are the FPU
  group's (Examples/Boom/FPU/Prims.lean; files here `open` its namespace);
  this adds

  * `reverse(x)` — x with its bits in the opposite order (wiring)
-/

namespace Examples.Boom.Exec

variable {S : XBlue.Sig}

/-- Bit i of x moved to bit w-1-i: the OR of each bit shifted into place by a
    constant, which synthesis turns into wires. -/
def reverse {w : Nat} (x : XBlue.RExpr S w) : XBlue.RExpr S w :=
  (List.range w).foldl (init := .const 0) fun acc i =>
    if h : sliceWidth i i ≤ w then
      .binop .or acc (.binop .shl (.zext (.slice x i i) w h) (.const (BitVec.ofNat w (w - 1 - i))))
    else acc

end Examples.Boom.Exec
