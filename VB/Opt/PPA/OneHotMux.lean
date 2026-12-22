-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import VB.Opt.PPA.DecodedLane
import VB.Proof.ExprEq

namespace VB.OneHotMux

/-- A shared low selector and a high selector decode four wide data lanes. -/
def rewrite {w} (fallback : Expr 1 → Expr w → Expr w → Expr w) (hi : Expr 1) (t e : Expr w) : Expr w :=
  match t, e with
  | .mux lo d c, .mux lo' b a =>
    if w ≥ 16 && eqA lo lo' then DecodedLane.four hi lo a b c d else fallback hi t e
  | _, _ => fallback hi t e

theorem eval_rewrite {w} (fallback : Expr 1 → Expr w → Expr w → Expr w)
    (ρ : Env) (μ : Mems)
    (hf : ∀ c t e, (fallback c t e).eval ρ μ = (Expr.mux c t e).eval ρ μ)
    (hi : Expr 1) (t e : Expr w) :
    (rewrite fallback hi t e).eval ρ μ = (Expr.mux hi t e).eval ρ μ := by
  unfold rewrite
  split
  · split
    · rename_i h
      simp only [Bool.and_eq_true] at h
      have he := eq_of_heq (eqA_sound _ _ h.2).2
      subst he; apply DecodedLane.eval_four
    · apply hf
  · apply hf

end VB.OneHotMux
