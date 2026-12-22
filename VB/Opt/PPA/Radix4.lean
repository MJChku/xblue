-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import VB.Sem

namespace VB.Radix4

/-- Each pair of multiplier bits selects one of four shared multiples. -/
def digit {w : Nat} (a b : Expr w) : Expr w :=
  let low := Expr.zext 2 b
  .mux (.cmp .eq low (.const 0)) (.const 0)
    (.mux (.cmp .eq low (.const 1)) a
      (.mux (.cmp .eq low (.const 2)) (.bin .mul a (.const 2)) (.bin .mul a (.const 3))))

def product {w : Nat} : Nat → Expr w → Expr w → Expr w
  | 0, a, b => .bin .mul a b
  | n + 1, a, b =>
    .bin .add (digit a b)
      (.bin .mul (product n a (.shift .lshr b (.const 2#2))) (.const 4))

private theorem eval_digit {w : Nat} (a b : Expr w) (ρ : Env) (μ : Mems) :
    (digit a b).eval ρ μ = a.eval ρ μ * BitVec.ofNat w ((b.eval ρ μ).toNat % 4) := by
  generalize h : (b.eval ρ μ).toNat % 4 = r
  have hr : r < 4 := h ▸ Nat.mod_lt _ (by decide)
  have hw : (b.eval ρ μ).setWidth 2 = BitVec.ofNat 2 r := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    change _ % 4 = r % 4
    rw [h, Nat.mod_eq_of_lt hr]
  have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases cases with h | h | h | h <;> subst r <;> simp [digit, Expr.eval, CmpOp.eval, BinOp.eval, hw, h]

theorem eval_product {w : Nat} (n : Nat) (a b : Expr w) (ρ : Env) (μ : Mems) :
    (product n a b).eval ρ μ = a.eval ρ μ * b.eval ρ μ := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    simp only [product, Expr.eval, BinOp.eval, ih, eval_digit, ShOp.eval]
    let x := b.eval ρ μ
    change _ + (a.eval ρ μ * (x >>> 2)) * 4 = a.eval ρ μ * x
    rw [BitVec.mul_assoc, ← BitVec.mul_add, BitVec.mul_comm (x >>> 2)]
    have high : x >>> 2 = BitVec.ofNat w (x.toNat / 4) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)).symm
    rw [high]
    change a.eval ρ μ * (BitVec.ofNat w (x.toNat % 4) +
      BitVec.ofNat w 4 * BitVec.ofNat w (x.toNat / 4)) = _
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.mod_add_div]
    simp

/-- Apply only to wide unsigned products. Other operators retain the existing fold. -/
def mkBin {w : Nat} (fold : Expr w → Expr w) (op : BinOp) (a b : Expr w) : Expr w :=
  match op, a, b with
  | .mul, .zext _ _, .zext (w := n) _ _ =>
      if n ≥ 16 then product ((n + 1) / 2) a b else fold (.bin op a b)
  | _, _, _ => fold (.bin op a b)

theorem eval_mkBin {w : Nat} (fold : Expr w → Expr w) (op : BinOp) (a b : Expr w)
    (ρ : Env) (μ : Mems) (hf : ∀ e, (fold e).eval ρ μ = e.eval ρ μ) :
    (mkBin fold op a b).eval ρ μ = (Expr.bin op a b).eval ρ μ := by
  unfold mkBin
  split
  · split
    · exact eval_product ..
    · apply hf
  · apply hf

end VB.Radix4
