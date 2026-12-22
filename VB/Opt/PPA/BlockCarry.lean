-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import VB.Opt.PPA.SignedProduct
import VB.Opt.PPA.CarryBits

namespace VB.BlockCarry

def block {w} (a b : Expr w) (lo n : Nat) : Expr w :=
  let carry := if lo = 0 then Expr.const 0#1
    else .cmp .ult (.un .not (.extract 0 lo b)) (.extract 0 lo a)
  let part := Expr.bin .add (.bin .add (.extract lo n a) (.extract lo n b)) (.zext n carry)
  .shift .shl (.zext w part) (.const (BitVec.ofNatLT (w := lo+1) lo (Nat.lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self)))

theorem eval_block {w} (a b : Expr w) (lo n : Nat) (ρ : Env) (μ : Mems) :
    (block a b lo n).eval ρ μ = PPA.CarryBits.block (a.eval ρ μ) (b.eval ρ μ) lo n := by
  by_cases h : lo = 0
  · subst lo; simp [block, PPA.CarryBits.block, Expr.eval, BinOp.eval, ShOp.eval, BitVec.ult]
  · simp [block, PPA.CarryBits.block, Expr.eval, BinOp.eval, CmpOp.eval, UnOp.eval, ShOp.eval, h]

def groups {w} (a b : Expr w) (step : Nat) : Nat → Expr w
  | 0 => .const 0
  | g+1 => .bin .or (groups a b step g) (block a b (g*step) (min step (w-g*step)))

theorem eval_groups {w} (a b : Expr w) (step g : Nat) (ρ : Env) (μ : Mems) :
    (groups a b step g).eval ρ μ = PPA.CarryBits.groups (a.eval ρ μ) (b.eval ρ μ) step g := by
  induction g with
  | zero => rfl
  | succ g ih => simp only [groups, PPA.CarryBits.groups, Expr.eval, BinOp.eval, ih, eval_block]

/-- The guard proves that the selected groups cover the full result, even
    for experimental widths. Unsupported widths keep the baseline adder. -/
def mkBin {w} (step : Nat) (fold : Expr w → Expr w) (op : BinOp) (a b : Expr w) : Expr w :=
  match op with
  | .add =>
    let count := (w + step - 1) / step
    if (w == 107 || w == 49) && w ≤ count*step then groups a b step count else fold (.bin .add a b)
  | op => SignedProduct.mkBin fold op a b

theorem eval_mkBin {w} (step : Nat) (fold : Expr w → Expr w) (op : BinOp) (a b : Expr w)
    (ρ : Env) (μ : Mems) (hf : ∀ e, (fold e).eval ρ μ = e.eval ρ μ) :
    (mkBin step fold op a b).eval ρ μ = (Expr.bin op a b).eval ρ μ := by
  unfold mkBin
  split
  · dsimp only
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [eval_groups, PPA.CarryBits.full _ _ _ _ h.2]
      rfl
    · apply hf
  · apply SignedProduct.eval_mkBin _ _ _ _ _ _ hf

end VB.BlockCarry
