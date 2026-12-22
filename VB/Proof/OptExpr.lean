-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import VB.OptDef
import VB.Proof.EvalReads

/-!
# The expression rewrite keeps the value

`eval_rwE`: with the recorded definitions holding in `ρ` (`DefsHold`), `rwE σ e`
evaluates as `e` does.
-/

namespace VB

theorem closed_eval : ∀ {w : Nat} (e : Expr w), Expr.closed e = true →
    ∀ (ρ ρ' : Env) (μ μ' : Mems), e.eval ρ μ = e.eval ρ' μ' := by
  intro w e
  induction e with
  | const v => intros; rfl
  | var x w => intro h; simp [Expr.closed] at h
  | mem m w a _ => intro h; simp [Expr.closed] at h
  | un op e ih => intro h ρ ρ' μ μ'; simp only [Expr.closed] at h; simp only [Expr.eval, ih h ρ ρ' μ μ']
  | bin op a b iha ihb =>
      intro h ρ ρ' μ μ'; simp only [Expr.closed, Bool.and_eq_true] at h
      simp only [Expr.eval, iha h.1 ρ ρ' μ μ', ihb h.2 ρ ρ' μ μ']
  | cmp op a b iha ihb =>
      intro h ρ ρ' μ μ'; simp only [Expr.closed, Bool.and_eq_true] at h
      simp only [Expr.eval, iha h.1 ρ ρ' μ μ', ihb h.2 ρ ρ' μ μ']
  | red op e ih => intro h ρ ρ' μ μ'; simp only [Expr.closed] at h; simp only [Expr.eval, ih h ρ ρ' μ μ']
  | shift op e n ihe ihn =>
      intro h ρ ρ' μ μ'; simp only [Expr.closed, Bool.and_eq_true] at h
      simp only [Expr.eval, ihe h.1 ρ ρ' μ μ', ihn h.2 ρ ρ' μ μ']
  | mux c t e ihc iht ihe =>
      intro h ρ ρ' μ μ'; simp only [Expr.closed, Bool.and_eq_true] at h
      simp only [Expr.eval, ihc h.1.1 ρ ρ' μ μ', iht h.1.2 ρ ρ' μ μ', ihe h.2 ρ ρ' μ μ']
  | concat a b iha ihb =>
      intro h ρ ρ' μ μ'; simp only [Expr.closed, Bool.and_eq_true] at h
      simp only [Expr.eval, iha h.1 ρ ρ' μ μ', ihb h.2 ρ ρ' μ μ']
  | repl n e ih => intro h ρ ρ' μ μ'; simp only [Expr.closed] at h; simp only [Expr.eval, ih h ρ ρ' μ μ']
  | zext v e ih => intro h ρ ρ' μ μ'; simp only [Expr.closed] at h; simp only [Expr.eval, ih h ρ ρ' μ μ']
  | sext v e ih => intro h ρ ρ' μ μ'; simp only [Expr.closed] at h; simp only [Expr.eval, ih h ρ ρ' μ μ']
  | extract lo v e ih => intro h ρ ρ' μ μ'; simp only [Expr.closed] at h; simp only [Expr.eval, ih h ρ ρ' μ μ']
  | dynExtract v e o ihe iho =>
      intro h ρ ρ' μ μ'; simp only [Expr.closed, Bool.and_eq_true] at h
      simp only [Expr.eval, ihe h.1 ρ ρ' μ μ', iho h.2 ρ ρ' μ μ']

theorem eval_fold1 {w : Nat} (e : Expr w) (ρ : Env) (μ : Mems) :
    (fold1 e).eval ρ μ = e.eval ρ μ := by
  unfold fold1
  split
  · rename_i h; simp only [Expr.eval]; exact (closed_eval e h #[] ρ #[] μ)
  · rfl

theorem eval_mkMux {w : Nat} (c : Expr 1) (t e : Expr w) (ρ : Env) (μ : Mems) :
    (mkMux c t e).eval ρ μ = (Expr.mux c t e).eval ρ μ := by
  unfold mkMux
  split
  · rename_i v; simp only [Expr.eval]; split <;> rfl
  · exact eval_fold1 _ ρ μ

theorem eval_mkZext {w : Nat} (v : Nat) (e : Expr w) (ρ : Env) (μ : Mems) :
    (mkZext v e).eval ρ μ = (Expr.zext v e).eval ρ μ := by
  unfold mkZext
  split
  · rename_i h; subst h; simp [Expr.eval]
  · exact eval_fold1 _ ρ μ

theorem eval_mkCmp {w : Nat} (op : CmpOp) (a b : Expr w) (ρ : Env) (μ : Mems) :
    (mkCmp op a b).eval ρ μ = (Expr.cmp op a b).eval ρ μ := by
  unfold mkCmp
  split
  · rename_i n e c
    split
    · rename_i hc
      simp only [Expr.eval]
      have h1 : ((Expr.eval ρ μ e).setWidth w).ult c = true := by
        rw [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_setWidth]
        have h2 := (Expr.eval ρ μ e).isLt
        have h3 := c.isLt
        have h4 : 2 ^ n ≤ c.toNat := hc
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      simp [CmpOp.eval, h1]
    · exact eval_fold1 _ ρ μ
  · exact eval_fold1 _ ρ μ

/-- The recorded definitions hold in `ρ`. -/
def DefsHold (σ : Defs) (ρ : Env) (μ : Mems) : Prop :=
  ∀ x a, σ[x]? = some a → ρ.getD x default = ⟨a.w, a.e.eval ρ μ⟩

theorem eval_rwEWith (cfg : PPARewrite.Config) (σ : Defs) (ρ : Env) (μ : Mems) (hσ : DefsHold σ ρ μ) :
    ∀ {w : Nat} (e : Expr w), (rwEWith cfg σ e).eval ρ μ = e.eval ρ μ := by
  intro w e
  induction e with
  | const v => rfl
  | var x w =>
      simp only [rwEWith]
      split
      · rename_i a ha
        split
        · rename_i h
          subst h
          have := hσ x a ha
          show _ = (ρ.getD x (Val.zero a.w)).get a.w
          rw [getD_zero_get, this]
          simp [Val.get]
        · rfl
      · rfl
  | mem m w a ih => simp only [rwEWith, Expr.eval, ih]
  | un op e ih => simp only [rwEWith, eval_fold1, Expr.eval, ih]
  | bin op a b iha ihb => simp only [rwEWith, PPARewrite.eval_bin _ _ _ _ _ ρ μ (fun e => eval_fold1 e ρ μ), Expr.eval, iha, ihb]
  | cmp op a b iha ihb => simp only [rwEWith, eval_mkCmp, Expr.eval, iha, ihb]
  | red op e ih => simp only [rwEWith, eval_fold1, Expr.eval, ih]
  | shift op e n ihe ihn => simp only [rwEWith, PPARewrite.eval_shift _ _ _ _ _ ρ μ (fun e => eval_fold1 e ρ μ), Expr.eval, ihe, ihn]
  | mux c t e ihc iht ihe => simp only [rwEWith, PPARewrite.eval_mux _ mkMux ρ μ (fun c t e => eval_mkMux c t e ρ μ), Expr.eval, ihc, iht, ihe]
  | concat a b iha ihb => simp only [rwEWith, eval_fold1, Expr.eval, iha, ihb]
  | repl n e ih => simp only [rwEWith, eval_fold1, Expr.eval, ih]
  | zext v e ih => simp only [rwEWith, eval_mkZext, Expr.eval, ih]
  | sext v e ih => simp only [rwEWith, eval_fold1, Expr.eval, ih]
  | extract lo v e ih => simp only [rwEWith, eval_fold1, Expr.eval, ih]
  | dynExtract v e o ihe iho => simp only [rwEWith, PPARewrite.eval_lane _ _ _ _ _ ρ μ (fun e => eval_fold1 e ρ μ), Expr.eval, ihe, iho]

abbrev eval_rwE := @eval_rwEWith {}

end VB
