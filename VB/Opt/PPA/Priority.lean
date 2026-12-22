-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import VB.Sem

namespace VB.Priority

/-- Group adjacent priority choices. Either predicate can enable the lower selector. -/
def group {w} (fallback : Expr 1 → Expr w → Expr w → Expr w) (c : Expr 1) (t e : Expr w) : Expr w :=
  match e with
  | .mux d u tail => .mux (.bin .or c d) (fallback c t u) tail
  | _ => fallback c t e

theorem eval_group {w} (fallback : Expr 1 → Expr w → Expr w → Expr w)
    (ρ : Env) (μ : Mems)
    (hf : ∀ c t e, (fallback c t e).eval ρ μ = (Expr.mux c t e).eval ρ μ)
    (c : Expr 1) (t e : Expr w) :
    (group fallback c t e).eval ρ μ = (Expr.mux c t e).eval ρ μ := by
  unfold group
  split
  · rename_i d u tail
    simp only [Expr.eval, BinOp.eval, BitVec.getLsbD_or, hf]
    cases (c.eval ρ μ).getLsbD 0 <;> cases (d.eval ρ μ).getLsbD 0 <;> rfl
  · apply hf

end VB.Priority
