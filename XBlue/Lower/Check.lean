-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import XBlue.Emit
import VB.Sim

/-!
# Testing a lowered module against its rule design

`agree d m n seed` runs the rule design (`Lower.ruleMachine d`) and a `VB`
module with the same ports (`Lower.lower d`, `lowerFast d`, or the shared
emission core `Emit.lowerShared d`) for `n` cycles of random inputs, `rst`
high in the first cycle only, and compares their outputs from the second
cycle on (the first cycle's outputs depend on the power-on registers, which
the two sides choose independently). It returns the first differing cycle.
-/

namespace XBlue
namespace LowerCheck

open VB (Val)

variable {S : Sig}

/-- Random input values for the module's ports (`clk` 0, `rst` as given). -/
def randInputs (m : VB.Module) (rst : Bool) (g : VB.Rng) : Array Val × VB.Rng := Id.run do
  let mut g := g
  let mut out : Array Val := #[]
  for h : j in [0:m.inputs.size] do
    let w := (m.vars.getD m.inputs[j] default).width
    if j == 0 then out := out.push (Val.zero 1)
    else if j == 1 then out := out.push ⟨1, if rst then 1#1 else 0#1⟩
    else
      let (n, g') := g.bits w
      g := g'
      out := out.push ⟨w, BitVec.ofNat w n⟩
  return (out, g)

/-- `none` if outputs agree on cycles `1 … n-1`, else the first differing cycle. -/
def agree (d : Design S) (m : VB.Module) (n : Nat) (seed : UInt64 := 1) : Option Nat := Id.run do
  let M := Lower.ruleMachine d
  let mut r : M.S := ⟨d.reset, Arrays.zero S.arrs⟩
  let mut s := m.zeroState
  let mut g : VB.Rng := ⟨seed⟩
  for c in [0:n] do
    let (i, g') := randInputs m (c == 0) g
    g := g'
    let o₁ := M.out r i
    let (o₂, s') := m.step s i
    if c > 0 && o₁ != o₂ then return some c
    r := M.next r i
    s := s'
  return none

end LowerCheck
end XBlue
