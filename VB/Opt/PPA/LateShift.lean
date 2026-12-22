-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import VB.Sem

namespace VB.LateShift

/-- Enable a clamp's bound checks in parallel with the variable shift. -/
def distribute {w k} (shift : Expr k → Expr w) (n : Expr k) : Expr w :=
  match n with
  | .mux lo (.const zero) (.mux inside raw (.const cap)) =>
    .mux lo (shift (.const zero)) (.mux inside (shift raw) (shift (.const cap)))
  | _ => shift n

theorem eval_distribute {w k} (shift : Expr k → Expr w) (n : Expr k)
    (ρ : Env) (μ : Mems) (f : BitVec k → BitVec w)
    (hf : ∀ x, (shift x).eval ρ μ = f (x.eval ρ μ)) :
    (distribute shift n).eval ρ μ = f (n.eval ρ μ) := by
  unfold distribute
  split
  · rename_i c a d raw cap
    simp only [Expr.eval, hf]
    cases (c.eval ρ μ).getLsbD 0 <;> cases (d.eval ρ μ).getLsbD 0 <;> rfl
  · apply hf

def eligible (a : AnyExpr) : Bool :=
  match a.e with
  | .mux _ (.const _) (.mux _ _ (.const _)) => true
  | _ => false

def mkShift {w k} (fold : Expr w → Expr w) (op : ShOp) (a : Expr w) (n : Expr k) : Expr w :=
  match n with
  | .zext v n' => distribute (fun i => fold (.shift op a (.zext v i))) n'
  | n => distribute (fun i => fold (.shift op a i)) n

theorem eval_mkShift {w k} (fold : Expr w → Expr w) (op : ShOp) (a : Expr w) (n : Expr k)
    (ρ : Env) (μ : Mems) (hf : ∀ e, (fold e).eval ρ μ = e.eval ρ μ) :
    (mkShift fold op a n).eval ρ μ = (Expr.shift op a n).eval ρ μ := by
  unfold mkShift
  split
  · apply eval_distribute (f := fun b => op.eval (a.eval ρ μ) (b.setWidth _).toNat)
    intro x; rw [hf]; rfl
  · apply eval_distribute (f := fun b => op.eval (a.eval ρ μ) b.toNat)
    intro x; rw [hf]; rfl

end VB.LateShift
