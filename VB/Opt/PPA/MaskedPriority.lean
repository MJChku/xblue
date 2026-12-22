-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import VB.Opt.PPA.OneHotMux

namespace VB.MaskedPriority

/-- For a priority pair with zero default, the two nonzero sources can be
    gated in parallel. The second enable explicitly excludes the first. -/
def pair {w} (c d : Expr 1) (t u : Expr w) : Expr w :=
  .bin .or (.mux c t (.const 0)) (.mux (.bin .and (.un .not c) d) u (.const 0))

theorem eval_pair {w} (c d : Expr 1) (t u : Expr w) (ρ : Env) (μ : Mems) :
    (pair c d t u).eval ρ μ = (Expr.mux c t (.mux d u (.const 0))).eval ρ μ := by
  cases h : (c.eval ρ μ).getLsbD 0 <;> cases k : (d.eval ρ μ).getLsbD 0 <;>
    simp_all [pair, Expr.eval, BinOp.eval, UnOp.eval]

def rewrite {w} (fallback : Expr 1 → Expr w → Expr w → Expr w) (c : Expr 1) (t e : Expr w) : Expr w :=
  match e with
  | .mux d u (.const z) =>
    if w ≥ 16 && z == 0 then pair c d t u else OneHotMux.rewrite fallback c t e
  | _ => OneHotMux.rewrite fallback c t e

theorem eval_rewrite {w} (fallback : Expr 1 → Expr w → Expr w → Expr w)
    (ρ : Env) (μ : Mems)
    (hf : ∀ c t e, (fallback c t e).eval ρ μ = (Expr.mux c t e).eval ρ μ)
    (c : Expr 1) (t e : Expr w) :
    (rewrite fallback c t e).eval ρ μ = (Expr.mux c t e).eval ρ μ := by
  unfold rewrite
  split
  · split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.2, eval_pair]
    · apply OneHotMux.eval_rewrite _ _ _ hf
  · apply OneHotMux.eval_rewrite _ _ _ hf

end VB.MaskedPriority
