-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import VB.Sem
import Init.GrindInstances.Ring.BitVec

namespace VB.SignedProduct
private def k : BitVec 128 := BitVec.ofNat 128 (2^64)
private theorem corrected (a b : BitVec 128) (sa sb : Bool) :
    (if sa then a - k else a) * (if sb then b - k else b) =
    a * b - (if sa then b * k else 0) - (if sb then a * k else 0) := by
  have hk : k * k = 0 := by decide
  cases sa <;> cases sb <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> grind
/-- Reconstruct a sign-filled upper half by subtracting 2^64. -/
def lo (x : Expr 128) : Expr 128 := .zext 128 (.extract 0 64 x)
def negative (x : Expr 128) : Expr 1 := .extract 64 1 x
def signedValue (x : Expr 128) : Expr 128 :=
  .mux (negative x) (.bin .sub (lo x) (.const k)) (lo x)

def term (s : Expr 1) (x : Expr 128) : Expr 128 :=
  .mux s (.bin .mul x (.const k)) (.const 0)

def product (a b : Expr 128) : Expr 128 :=
  let valid := Expr.bin .and (.cmp .eq a (signedValue a)) (.cmp .eq b (signedValue b))
  .mux valid
    (.bin .sub (.bin .sub (.bin .mul (lo a) (lo b)) (term (negative a) (lo b)))
      (term (negative b) (lo a)))
    (.bin .mul a b)

theorem eval_product (a b : Expr 128) (ρ : Env) (μ : Mems) :
    (product a b).eval ρ μ = a.eval ρ μ * b.eval ρ μ := by
  change (if _ then _ else _) = _
  split
  · rename_i h
    simp [Expr.eval, BinOp.eval, CmpOp.eval] at h
    obtain ⟨ha, hb⟩ := h
    rw [ha, hb]
    simp only [Expr.eval, BinOp.eval, term, signedValue, corrected]
  · rfl

private def eligible {w : Nat} : Expr w → Bool
  | .var .. | .concat .. => true
  | _ => false

def mkBin {w : Nat} (fold : Expr w → Expr w) (op : BinOp) (a b : Expr w) : Expr w :=
  match op with
  | .mul => if h : w = 128 then
      if eligible a && eligible b then h.symm ▸ product (h ▸ a) (h ▸ b) else fold (.bin .mul a b)
    else fold (.bin .mul a b)
  | _ => fold (.bin op a b)

theorem eval_mkBin {w : Nat} (fold : Expr w → Expr w) (op : BinOp) (a b : Expr w)
    (ρ : Env) (μ : Mems) (hf : ∀ e, (fold e).eval ρ μ = e.eval ρ μ) :
    (mkBin fold op a b).eval ρ μ = (Expr.bin op a b).eval ρ μ := by
  unfold mkBin
  split
  · split
    · rename_i h
      subst w
      split
      · exact eval_product ..
      · apply hf
    · apply hf
  · apply hf

end VB.SignedProduct
