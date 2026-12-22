-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import VB.Elab
import VB.Sem

/-!
# P9 `ElabWidths`: the extension nodes agree with IEEE 1800-2017 §11.8

`Elab.ext e w s` is how elaboration extends an operand to the width `w` of
its context (zero-extending, or sign-extending when the context is signed,
§11.8.2). Here its evaluation is related to the reference meaning on
integers, and the signed-division operator to truncating integer division.

The statement of `sdiv_spec` in `VB/PLAN.md` read `% 2^w`, which is wrong for
negative quotients (`w = 4`, `a = -3`, `b = 2`: the quotient is `-1`, but
`-1 % 16 = 15`); the result is the quotient wrapped to the signed range of
`w` bits, `Int.bmod _ (2^w)`.
-/

namespace VB

theorem ext_zext {v : Nat} (e : Expr v) (w : Nat) (ρ : Env) (μ : Mems) (_ : v ≤ w) :
    (Elab.ext e w false).eval ρ μ = (e.eval ρ μ).setWidth w := by
  unfold Elab.ext
  split
  · rename_i h
    subst h
    simp
  · rfl

theorem ext_sext {v : Nat} (e : Expr v) (w : Nat) (ρ : Env) (μ : Mems) (hvw : v ≤ w) :
    ((Elab.ext e w true).eval ρ μ).toInt = (e.eval ρ μ).toInt := by
  unfold Elab.ext
  split
  · rename_i h
    subst h
    rfl
  · exact BitVec.toInt_signExtend_of_le hvw

/-- Signed division is truncating integer division, wrapped to `w` bits. -/
theorem sdiv_spec {w : Nat} (a b : BitVec w) (hb : b ≠ 0) :
    (BinOp.sdiv.eval a b).toInt = Int.bmod (a.toInt.tdiv b.toInt) (2 ^ w) := by
  simp only [BinOp.eval, if_neg hb]
  exact BitVec.toInt_sdiv a b

/-- Signed remainder takes the sign of the dividend. -/
theorem srem_spec {w : Nat} (a b : BitVec w) (hb : b ≠ 0) :
    (BinOp.srem.eval a b).toInt = a.toInt.tmod b.toInt := by
  simp only [BinOp.eval, if_neg hb]
  exact BitVec.toInt_srem a b

end VB
