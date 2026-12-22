-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Std.Tactic.BVDecide

/-! Rewrites that put dynamic selects and shifts in the form `bv_decide`
reads: shift amounts as bit-vectors rather than `toNat`. -/

namespace XBlue.Corr.BV

theorem extractLsb'_toNat {w v : Nat} (x : BitVec w) (i : BitVec v) (len : Nat) :
    x.extractLsb' i.toNat len = (x >>> i).setWidth len := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb', BitVec.toNat_ushiftRight, BitVec.toNat_setWidth]

theorem shiftLeft_toNat {w v : Nat} (x : BitVec w) (i : BitVec v) : x <<< i.toNat = x <<< i :=
  BitVec.shiftLeft_eq'.symm

theorem ushiftRight_toNat {w v : Nat} (x : BitVec w) (i : BitVec v) : x >>> i.toNat = x >>> i := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight]

/-- A mux on a bit-vector comparison as `bif`, with no decidability
    instance inside the term (so its operands can be generalized). -/
theorem ite_eq {w v : Nat} (a b : BitVec w) (x y : BitVec v) [inst : Decidable (a = b)] :
    @ite _ (a = b) inst x y = bif a == b then x else y := by
  by_cases h : a = b
  · simp [h]
  · have : (a == b) = false := by simpa using h
    simp [h, this]

/-- A mux on a Boolean condition (`x.ult y = true`, …) as `bif`, with no
    decidability instance inside the term. -/
theorem ite_true {v : Nat} (c : Bool) (x y : BitVec v) [inst : Decidable (c = true)] :
    @ite _ (c = true) inst x y = bif c then x else y := by
  cases c <;> simp

/-- Zero-extension spelled as a concatenation with zeros is `zeroExtend`
    (the two circuits spell widening differently; this is one normal form). -/
theorem zero_append {k w : Nat} (x : BitVec w) : (0#k).append x = x.zeroExtend (k + w) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_append, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (a := x.toNat) (b := 2^(k+w))
    (by have := x.isLt; have : 2^w ≤ 2^(k+w) := Nat.pow_le_pow_right (by omega) (by omega); omega)]

end XBlue.Corr.BV
