-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import VB.Opt.PPA.LaneSelect

namespace VB.DecodedLane

private def gated {w} (c : Expr 1) (v : Expr w) : Expr w :=
  .mux c v (.const 0)

def four {w} (hi lo : Expr 1) (a b c d : Expr w) : Expr w :=
  let nHi := Expr.un .not hi
  let nLo := Expr.un .not lo
  .bin .or (.bin .or (gated (.bin .and nHi nLo) a) (gated (.bin .and nHi lo) b))
           (.bin .or (gated (.bin .and hi nLo) c) (gated (.bin .and hi lo) d))

theorem eval_four {w} (hi lo : Expr 1) (a b c d : Expr w) (ρ : Env) (μ : Mems) :
    (four hi lo a b c d).eval ρ μ = (Expr.mux hi (.mux lo d c) (.mux lo b a)).eval ρ μ := by
  cases h : (hi.eval ρ μ).getLsbD 0 <;> cases l : (lo.eval ρ μ).getLsbD 0 <;>
    simp_all [four, gated, Expr.eval, BinOp.eval, UnOp.eval]

def choose {n w} (i : Expr n) (leaf : Nat → Expr w) : Nat → Nat → Expr w
  | 0, base => leaf base
  | 1, base => LaneSelect.choose i leaf 1 base
  | bits+2, base =>
    let high := base + 2^(bits+1)
    four (.extract (bits+1) 1 i) (.extract bits 1 i)
      (choose i leaf bits base) (choose i leaf bits (base+2^bits))
      (choose i leaf bits high) (choose i leaf bits (high+2^bits))

theorem eval_choose {n w} (i : Expr n) (leaf : Nat → Expr w) (ρ : Env) (μ : Mems) :
    ∀ bits base, (choose i leaf bits base).eval ρ μ = (LaneSelect.choose i leaf bits base).eval ρ μ
  | 0, _ => rfl
  | 1, _ => rfl
  | bits+2, base => by
    simp only [choose, eval_four, LaneSelect.choose, Expr.eval, eval_choose i leaf ρ μ bits]
    split <;> split <;> rfl

def select {k n p} (w : Nat) (a : Expr k) (idx : Expr n) (stride : BitVec p) : Expr w :=
  choose idx (fun i => .extract ((BitVec.ofNat p i * stride).toNat) w a) n 0

theorem eval_select {k n p} (w : Nat) (a : Expr k) (idx : Expr n) (stride : BitVec p)
    (ρ : Env) (μ : Mems) : (select w a idx stride).eval ρ μ =
    (Expr.dynExtract w a (.bin .mul (.zext p idx) (.const stride))).eval ρ μ := by
  rw [select, eval_choose]
  exact LaneSelect.eval_select ..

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

end VB.DecodedLane
