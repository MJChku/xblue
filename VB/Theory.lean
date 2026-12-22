-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import VB.Sim
import Std.Tactic.BVDecide

/-!
# VB: theorems about the semantics

Proved here:

* `Module.den_congr` — hierarchy congruence: replacing every instance of a
  module by an equivalent machine gives an equivalent module;
* `Module.flatDen_equiv_den` — for a module without instances the
  hierarchical and the flat denotation agree;
* `Module.equiv_of_evalComb` — `sameState`: two modules that differ only in
  their combinational items, with equal combinational evaluation, are
  equivalent; `Module.evalComb_congr` reduces that to item-wise equality,
  which for expressions is a bit-vector identity (`bv_decide`, see
  `addComm_equiv`).

The Mealy-level facts (`Equiv` is an equivalence relation, bisimulation
preserves traces, `run`/`outs` lemmas) are in `VB.Mealy`; the simulator
facts (`Module.step_out`, `Module.step_next`, `Module.simulate_eq`) in
`VB.Sim`. Flattening soundness and design-level congruence are planned in
`VB/PLAN.md`.
-/

namespace VB
open Mealy

/-- Instance output functions are equal when the instance states are
    pairwise bisimilar. -/
theorem Module.koutOf_eq (m : Module) (k₁ k₂ : Fin m.insts.size → Machine)
    (ks : (k : Fin m.insts.size) → (k₁ k).S) (kt : (k : Fin m.insts.size) → (k₂ k).S)
    (h : ∀ k x, (k₁ k).out (ks k) x = (k₂ k).out (kt k) x) :
    m.koutOf k₁ ks = m.koutOf k₂ kt := by
  funext k x
  unfold Module.koutOf
  by_cases hk : k < m.insts.size
  · simp only [hk, dite_true]; exact h _ x
  · simp only [hk, dite_false]

/-- **Hierarchy congruence.** Equivalent instances give equivalent parents. -/
theorem Module.den_congr (m : Module) (k₁ k₂ : Fin m.insts.size → Machine)
    (h : ∀ k, Equiv (k₁ k) (k₂ k)) : Equiv (m.den k₁) (m.den k₂) := by
  let R := fun k => Classical.choose (h k)
  have hR : ∀ k, Bisim (k₁ k) (k₂ k) (R k) ∧
      (∀ s, (k₁ k).init s → ∃ t, (k₂ k).init t ∧ R k s t) ∧
      (∀ t, (k₂ k).init t → ∃ s, (k₁ k).init s ∧ R k s t) :=
    fun k => Classical.choose_spec (h k)
  refine ⟨fun s t => s.1 = t.1 ∧ ∀ k, R k (s.2 k) (t.2 k), ?_, ?_, ?_⟩
  · rintro ⟨s, ks⟩ ⟨t, kt⟩ ⟨hst, hk⟩ i
    simp only at hst hk
    subst hst
    have hko : m.koutOf k₁ ks = m.koutOf k₂ kt :=
      m.koutOf_eq k₁ k₂ ks kt fun k x => ((hR k).1 _ _ (hk k) x).1
    refine ⟨?_, ?_, ?_⟩
    · show m.readOuts (m.cycleEnv (m.koutOf k₁ ks) s i) = m.readOuts (m.cycleEnv (m.koutOf k₂ kt) s i)
      rw [hko]
    · show m.nextF (m.cycleEnv (m.koutOf k₁ ks) s i) s = m.nextF (m.cycleEnv (m.koutOf k₂ kt) s i) s
      rw [hko]
    · intro k
      show R k ((k₁ k).next (ks k) (m.kidIns (m.cycleEnv (m.koutOf k₁ ks) s i) s.mems k))
        ((k₂ k).next (kt k) (m.kidIns (m.cycleEnv (m.koutOf k₂ kt) s i) s.mems k))
      rw [hko]
      exact ((hR k).1 _ _ (hk k) _).2
  · rintro ⟨s, ks⟩ ⟨hs, hks⟩
    refine ⟨(s, fun k => Classical.choose ((hR k).2.1 (ks k) (hks k))), ⟨hs, fun k => ?_⟩, rfl, fun k => ?_⟩
    · exact (Classical.choose_spec ((hR k).2.1 (ks k) (hks k))).1
    · exact (Classical.choose_spec ((hR k).2.1 (ks k) (hks k))).2
  · rintro ⟨t, kt⟩ ⟨ht, hkt⟩
    refine ⟨(t, fun k => Classical.choose ((hR k).2.2 (kt k) (hkt k))), ⟨ht, fun k => ?_⟩, rfl, fun k => ?_⟩
    · exact (Classical.choose_spec ((hR k).2.2 (kt k) (hkt k))).1
    · exact (Classical.choose_spec ((hR k).2.2 (kt k) (hkt k))).2

/-- For a module without instances, the hierarchical denotation is the flat
    one. -/
theorem Module.flatDen_equiv_den (m : Module) (h0 : m.insts.size = 0)
    (kid : Fin m.insts.size → Machine) : Equiv m.flatDen (m.den kid) := by
  have empty : ∀ k : Fin m.insts.size, False := fun k => by have := k.2; omega
  have hko : ∀ ks, m.koutOf kid ks = fun _ _ => #[] := by
    intro ks; funext k x
    unfold Module.koutOf
    have : ¬ k < m.insts.size := by omega
    simp only [this, dite_false]
  refine Equiv.of_map (M := m.flatDen) (N := m.den kid)
    (fun s => (s, fun k => (empty k).elim)) ?_ ?_ ?_ ?_
  · intro s i
    show m.readOuts (m.cycleEnv (fun _ _ => #[]) s i) = m.readOuts (m.cycleEnv (m.koutOf kid _) s i)
    rw [hko]
  · intro s i
    show (m.nextF (m.cycleEnv (fun _ _ => #[]) s i) s, fun k => (empty k).elim) =
      (m.nextF (m.cycleEnv (m.koutOf kid _) s i) s, _)
    rw [hko]
    congr 1
    funext k; exact (empty k).elim
  · intro s hs
    exact ⟨hs, fun k => (empty k).elim⟩
  · rintro ⟨s, ks⟩ ⟨hs, _⟩
    refine ⟨s, hs, ?_⟩
    show (s, _) = (s, ks)
    congr 1
    funext k; exact (empty k).elim

/-- **sameState.** Two modules that differ only in their combinational items
    and whose combinational evaluation agrees are equivalent (the state
    relation is equality). -/
theorem Module.equiv_of_evalComb (m : Module) (c : Array CombItem)
    (kid : Fin m.insts.size → Machine)
    (h : ∀ μ kout ρ, m.evalComb μ kout ρ = ({ m with comb := c } : Module).evalComb μ kout ρ) :
    Equiv (m.den kid) (({ m with comb := c } : Module).den kid) := by
  have hc : ∀ kout s i, (({ m with comb := c } : Module)).cycleEnv kout s i = m.cycleEnv kout s i :=
    fun kout s i => (h s.mems kout (m.start s i)).symm
  refine Equiv.of_map (M := m.den kid) (N := ({ m with comb := c } : Module).den kid) id ?_ ?_
    (fun _ h => h) (fun t ht => ⟨t, ht, rfl⟩)
  · intro s i
    simp only [Module.den, hc] <;> rfl
  · intro s i
    simp only [Module.den, hc] <;> rfl

theorem foldl_congr {α β γ : Type} (f : α → β → α) (g : α → γ → α) :
    ∀ (l₁ : List β) (l₂ : List γ), l₁.length = l₂.length →
      (∀ i (h₁ : i < l₁.length) (h₂ : i < l₂.length) a, f a l₁[i] = g a l₂[i]) →
      ∀ a, l₁.foldl f a = l₂.foldl g a
  | [], [], _, _, _ => rfl
  | x :: xs, y :: ys, hl, h, a => by
      have h0 := h 0 (by simp) (by simp) a
      simp only [List.getElem_cons_zero] at h0
      simp only [List.foldl_cons, h0]
      exact foldl_congr f g xs ys (by simpa using hl)
        (fun i h₁ h₂ a => h (i + 1) (by simpa using h₁) (by simpa using h₂) a) _
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl

/-- Item-wise equal combinational items evaluate equally. -/
theorem Module.evalComb_congr (m : Module) (c : Array CombItem) (hs : m.comb.size = c.size)
    (h : ∀ i (h₁ : i < m.comb.size) (h₂ : i < c.size) μ kout ρ,
      m.combStep μ kout ρ m.comb[i] = ({ m with comb := c } : Module).combStep μ kout ρ c[i])
    (μ : Mems) (kout : Nat → Array Val → Array Val) (ρ : Env) :
    m.evalComb μ kout ρ = ({ m with comb := c } : Module).evalComb μ kout ρ := by
  unfold Module.evalComb
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact foldl_congr _ _ _ _ (by simpa using hs)
    (fun i h₁ h₂ a => by simpa using h i (by simpa using h₁) (by simpa using h₂) μ kout a) ρ

/-- Example of the bit-vector side condition: an 8-bit `(a + b) ^ b` and
    `(b + a) ^ b` evaluate equally in every environment; after unfolding the
    evaluator the goal is a fixed-width identity closed by `bv_decide`. -/
theorem addComm_equiv (x y : Nat) (ρ : Env) (μ : Mems) :
    (Expr.bin .xor (.bin .add (.var x 8) (.var y 8)) (.var y 8)).eval ρ μ =
      (Expr.bin .xor (.bin .add (.var y 8) (.var x 8)) (.var y 8)).eval ρ μ := by
  simp only [Expr.eval, BinOp.eval]
  generalize (ρ.getD x (Val.zero 8)).get 8 = a
  generalize (ρ.getD y (Val.zero 8)).get 8 = b
  bv_decide

end VB
