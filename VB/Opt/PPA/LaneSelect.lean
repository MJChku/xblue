-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import VB.Sem

namespace VB.LaneSelect

/-- Decode a small word index as a binary tree of constant slices. -/
def choose {n w} (i : Expr n) (leaf : Nat → Expr w) : Nat → Nat → Expr w
  | 0, base => leaf base
  | bits + 1, base => .mux (.extract bits 1 i)
      (choose i leaf bits (base + 2^bits)) (choose i leaf bits base)

theorem eval_choose {n w} (i : Expr n) (leaf : Nat → Expr w) (ρ : Env) (μ : Mems)
    (bits base : Nat) : (choose i leaf bits base).eval ρ μ =
      (leaf (base + (i.eval ρ μ).toNat % 2^bits)).eval ρ μ := by
  induction bits generalizing base with
  | zero => simp [choose, Nat.mod_one]
  | succ bits ih =>
    simp only [choose, Expr.eval, BitVec.getLsbD_extractLsb', Nat.zero_lt_succ,
      decide_true, Bool.true_and, Nat.add_zero, ih]
    simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, Nat.mod_pow_succ]
    split
    · rename_i h; rw [h]; simp [Nat.add_assoc, Nat.add_comm]
    · rename_i h
      have hz : (i.eval ρ μ).toNat / 2^bits % 2 = 0 := by omega
      simp [hz]

def select {k n p} (w : Nat) (a : Expr k) (idx : Expr n) (stride : BitVec p) : Expr w :=
  choose idx (fun i => .extract ((BitVec.ofNat p i * stride).toNat) w a) n 0

theorem eval_select {k n p} (w : Nat) (a : Expr k) (idx : Expr n) (stride : BitVec p)
    (ρ : Env) (μ : Mems) : (select w a idx stride).eval ρ μ =
    (Expr.dynExtract w a (.bin .mul (.zext p idx) (.const stride))).eval ρ μ := by
  rw [select, eval_choose]
  simp only [Nat.mod_eq_of_lt (idx.eval ρ μ).isLt, Nat.zero_add, Expr.eval, BinOp.eval]
  have h : BitVec.ofNat p (idx.eval ρ μ).toNat = (idx.eval ρ μ).setWidth p := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  rw [h]

def rewrite {k p} (w : Nat) (fold : Expr w → Expr w) (a : Expr k) (addr : Expr p) : Expr w :=
  match addr with
  | .bin .mul (.zext (w := n) _ idx) (.const stride) =>
    if n ≤ 6 && stride.toNat == w && !(w &&& (w-1) == 0) then select w a idx stride
    else fold (.dynExtract w a addr)
  | _ => fold (.dynExtract w a addr)

theorem eval_rewrite {k p} (w : Nat) (fold : Expr w → Expr w) (a : Expr k) (addr : Expr p)
    (ρ : Env) (μ : Mems) (hf : ∀ e, (fold e).eval ρ μ = e.eval ρ μ) :
    (rewrite w fold a addr).eval ρ μ = (Expr.dynExtract w a addr).eval ρ μ := by
  unfold rewrite
  split
  · split
    · apply eval_select
    · apply hf
  · apply hf

end VB.LaneSelect
