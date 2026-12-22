-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import VB.Theory

/-!
# P1 `WellShaped`: environments keep their shape

Executing statements, combinational items and a whole cycle never changes
the widths of variables or the shape of the memories.
-/

namespace VB

def Module.envOK (m : Module) (ρ : Env) : Prop :=
  ρ.size = m.vars.size ∧ ∀ i (h : i < ρ.size), (ρ[i]).w = (m.vars[i]!).width

def Module.memsOK (m : Module) (μ : Mems) : Prop :=
  μ.size = m.mems.size ∧ ∀ k (h : k < μ.size),
    (μ[k]).size = (m.mems[k]!).depth ∧ ∀ v ∈ μ[k], v.w = (m.mems[k]!).width

theorem Val.insert_w {v : Nat} (old : Val) (lo : Nat) (x : BitVec v) :
    (old.insert lo x).w = old.w := by
  unfold Val.insert; split <;> rfl

theorem Module.envOK_modify (m : Module) (ρ : Env) (i : Nat) (f : Val → Val)
    (hf : ∀ v, (f v).w = v.w) (h : m.envOK ρ) : m.envOK (ρ.modify i f) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simpa using h1, fun j hj => ?_⟩
  have hj' : j < ρ.size := by simpa using hj
  simp only [Array.getElem_modify]
  split
  · rw [hf]; exact h2 j hj'
  · exact h2 j hj'

theorem Loc.writeEnv_envOK (m : Module) {w : Nat} (x : BitVec w) (l : Loc) (ρ : Env) :
    m.envOK ρ → m.envOK (l.writeEnv x ρ) := by
  intro h
  cases l with
  | var i lo v => exact m.envOK_modify ρ i _ (fun v => Val.insert_w _ _ _) h
  | mem _ _ _ _ => exact h

theorem Array.all_w_modify (arr : Array Val) (W a : Nat) (f : Val → Val)
    (hf : ∀ v, (f v).w = v.w) (h : ∀ v ∈ arr, v.w = W) : ∀ v ∈ arr.modify a f, v.w = W := by
  intro v hv
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hv
  have hj' : j < arr.size := by simpa using hj
  simp only [Array.getElem_modify]
  split
  · rw [hf]; exact h _ (Array.getElem_mem _)
  · exact h _ (Array.getElem_mem _)

theorem Module.memsOK_modify (m : Module) (μ : Mems) (k a : Nat) {v : Nat} (lo : Nat)
    (x : BitVec v) (h : m.memsOK μ) :
    m.memsOK (μ.modify k (·.modify a (·.insert lo x))) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simpa using h1, fun j hj => ?_⟩
  have hj' : j < μ.size := by simpa using hj
  obtain ⟨h3, h4⟩ := h2 j hj'
  simp only [Array.getElem_modify]
  split
  · refine ⟨by simpa using h3, ?_⟩
    exact Array.all_w_modify _ _ _ _ (fun v => Val.insert_w _ _ _) h4
  · exact ⟨h3, h4⟩

theorem Stmt.exec_envOK (m : Module) (μ : Mems) (s : Stmt) (cur : Env) (pend : Env × Mems) :
    m.envOK cur → m.envOK pend.1 → m.memsOK pend.2 →
    m.envOK (s.exec μ cur pend).1 ∧ m.envOK (s.exec μ cur pend).2.1 ∧
      m.memsOK (s.exec μ cur pend).2.2 := by
  induction s generalizing cur pend with
  | skip => intro h1 h2 h3; exact ⟨h1, h2, h3⟩
  | seq a b iha ihb =>
      intro h1 h2 h3
      obtain ⟨g1, g2, g3⟩ := iha cur pend h1 h2 h3
      exact ihb _ _ g1 g2 g3
  | ite c t e iht ihe =>
      intro h1 h2 h3
      unfold Stmt.exec
      split
      · exact iht cur pend h1 h2 h3
      · exact ihe cur pend h1 h2 h3
  | assign nb lv e =>
      intro h1 h2 h3
      cases nb with
      | false =>
          exact ⟨Loc.writeEnv_envOK m _ _ _ h1, h2, h3⟩
      | true =>
          obtain ⟨p1, p2⟩ := pend
          simp only at h2 h3
          unfold Stmt.exec
          cases hl : lv.loc cur μ with
          | var i lo v =>
              simp only [Loc.write]
              exact ⟨h1, m.envOK_modify _ i _ (fun v => Val.insert_w _ _ _) h2, h3⟩
          | mem k a lo v =>
              simp only [Loc.write]
              exact ⟨h1, h2, m.memsOK_modify _ k a lo _ h3⟩

theorem Module.vars_getElem!_eq (m : Module) (i : Nat) : m.vars[i]! = m.vars.getD i default := by
  simp only [Array.getD_eq_getD_getElem?, getElem!_def]
  cases m.vars[i]? <;> rfl

theorem Module.envOK_set! (m : Module) (ρ : Env) (x : Nat) (v : Val)
    (hv : v.w = (m.vars.getD x default).width) (h : m.envOK ρ) : m.envOK (ρ.set! x v) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simpa using h1, fun j hj => ?_⟩
  have hj' : j < ρ.size := by simpa using hj
  simp only [Array.set!_eq_setIfInBounds]
  rw [Array.getElem_setIfInBounds]
  split
  · subst_vars
    rw [m.vars_getElem!_eq]; exact hv
  · exact h2 j hj'

theorem List.foldl_inv {α β : Type} (P : β → Prop) (f : β → α → β) (l : List α) (b : β)
    (h0 : P b) (hs : ∀ x ∈ l, ∀ b, P b → P (f b x)) : P (l.foldl f b) := by
  induction l generalizing b with
  | nil => exact h0
  | cons x xs ih =>
      exact ih _ (hs x (by simp) b h0) (fun y hy => hs y (by simp [hy]))

theorem Module.startBase_envOK (m : Module) (s : FState) : m.envOK (m.startBase s) := by
  unfold Module.startBase
  refine ⟨by simp, fun j hj => ?_⟩
  simp only [Array.getElem_mapIdx]
  rw [m.vars_getElem!_eq]
  have : j < m.vars.size := by simpa using hj
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem this]
  split <;> simp [Val.zero]

theorem Module.start_envOK (m : Module) (s : FState) (i : Array Val) : m.envOK (m.start s i) := by
  unfold Module.start
  apply List.foldl_inv
  · exact m.startBase_envOK s
  · intro x _ b hb
    exact m.envOK_set! _ _ _ rfl hb

theorem Stmt.exec_cur_envOK (m : Module) (μ : Mems) (s : Stmt) (cur : Env) (pend : Env × Mems) :
    m.envOK cur → m.envOK (s.exec μ cur pend).1 := by
  induction s generalizing cur pend with
  | skip => exact id
  | seq a b iha ihb => intro h; exact ihb _ _ (iha cur pend h)
  | ite c t e iht ihe =>
      intro h
      unfold Stmt.exec
      split
      · exact iht cur pend h
      · exact ihe cur pend h
  | assign nb lv e =>
      intro h
      cases nb with
      | false => exact Loc.writeEnv_envOK m _ _ _ h
      | true => exact h

theorem Module.combStep_envOK (m : Module) (μ : Mems) (kout : Nat → Array Val → Array Val)
    (it : CombItem) (ρ : Env) : m.envOK ρ → m.envOK (m.combStep μ kout ρ it) := by
  intro h
  cases it with
  | assign lv e => exact Loc.writeEnv_envOK m _ _ _ h
  | proc ws body =>
      unfold Module.combStep
      apply Stmt.exec_cur_envOK
      apply List.foldl_inv (fun ρ => m.envOK ρ) _ ws ρ h
      intro x _ b hb
      exact m.envOK_modify _ _ _ (fun v => rfl) hb
  | instOut k j lv => exact Loc.writeEnv_envOK m _ _ _ h

theorem Module.evalComb_envOK (m : Module) (μ : Mems) (kout : Nat → Array Val → Array Val)
    (ρ : Env) : m.envOK ρ → m.envOK (m.evalComb μ kout ρ) := by
  intro h
  unfold Module.evalComb
  rw [← Array.foldl_toList]
  exact List.foldl_inv _ _ _ _ h fun it _ b hb => m.combStep_envOK μ kout it b hb

theorem Module.seqNext_ok (m : Module) (ρ : Env) (μ : Mems) (hρ : m.envOK ρ) (hμ : m.memsOK μ) :
    m.envOK (m.seqNext ρ μ).1 ∧ m.memsOK (m.seqNext ρ μ).2 := by
  unfold Module.seqNext
  rw [← Array.foldl_toList]
  refine List.foldl_inv (fun p : Env × Mems => m.envOK p.1 ∧ m.memsOK p.2) _ _ _ ⟨hρ, hμ⟩ ?_
  intro b _ p hp
  obtain ⟨g1, g2, g3⟩ := Stmt.exec_envOK m μ b.body ρ p hρ hp.1 hp.2
  exact ⟨g2, g3⟩

theorem Array.getD_of_lt {α : Type} (a : Array α) (i : Nat) (d : α) (h : i < a.size) :
    a.getD i d = a[i] := by
  simp [Array.getD_eq_getD_getElem?, h]

theorem Module.mems_getElem!_eq (m : Module) (i : Nat) : m.mems[i]! = m.mems.getD i default := by
  simp only [Array.getD_eq_getD_getElem?, getElem!_def]
  cases m.mems[i]? <;> rfl

theorem Module.memsOK_iff (m : Module) (μ : Mems) : m.memsOK μ ↔
    (μ.size = m.mems.size ∧ ∀ x, x < m.mems.size →
      (μ.getD x #[]).size = (m.mems.getD x default).depth ∧
        ((μ.getD x #[]).all fun v => v.w == (m.mems.getD x default).width) = true) := by
  unfold Module.memsOK
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun x hx => ?_⟩
    have hx' : x < μ.size := by omega
    obtain ⟨a, b⟩ := h2 x hx'
    rw [m.mems_getElem!_eq] at a b
    rw [Array.getD_of_lt _ _ _ hx']
    refine ⟨a, ?_⟩
    rw [Array.all_eq_true_iff_forall_mem]
    intro v hv
    simpa using b v hv
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun x hx' => ?_⟩
    have hx : x < m.mems.size := by omega
    obtain ⟨a, b⟩ := h2 x hx
    rw [m.mems_getElem!_eq]
    rw [Array.getD_of_lt _ _ _ hx'] at a b
    refine ⟨a, fun v hv => ?_⟩
    rw [Array.all_eq_true_iff_forall_mem] at b
    simpa using b v hv

theorem Module.restrict_getD (m : Module) (ρ : Env) (x : Nat) (hx : x < m.vars.size) :
    (m.restrict ρ).getD x default =
      if (m.vars.getD x default).isState then
        ⟨(m.vars.getD x default).width,
          (ρ.getD x (Val.zero (m.vars.getD x default).width)).get (m.vars.getD x default).width⟩
      else Val.zero (m.vars.getD x default).width := by
  unfold Module.restrict
  have hr : x < (Array.mapIdx (fun i d => if d.isState = true then
      ({ w := d.width, bv := (ρ.getD i (Val.zero d.width)).get d.width } : Val)
      else Val.zero d.width) m.vars).size := by simpa using hx
  rw [Array.getD_of_lt _ _ _ hr, Array.getD_of_lt _ _ _ hx, Array.getElem_mapIdx]

theorem Module.okState_next (m : Module) (s : FState) (i : Array Val) :
    m.okState s = true → (∀ d ∈ m.vars, d.init = none) → m.okState (m.flatDen.next s i) = true := by
  intro hs hinit
  have hmems : m.memsOK s.mems := by
    unfold Module.okState at hs
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hs
    exact (m.memsOK_iff _).2 ⟨hs.1.2, hs.2⟩
  have hρ : m.envOK (m.cycleEnv (fun _ _ => #[]) s i) :=
    m.evalComb_envOK _ _ _ (m.start_envOK s i)
  obtain ⟨_, hm⟩ := m.seqNext_ok _ _ hρ hmems
  rw [m.memsOK_iff] at hm
  show m.okState (m.nextF _ s) = true
  unfold Module.nextF Module.okState
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨by simp [Module.restrict], fun x hx => ?_⟩, hm.1⟩, hm.2⟩
  have hin := hinit (m.vars.getD x default) (by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hx]; exact Array.getElem_mem _)
  rw [hin]
  refine ⟨⟨?_, ?_⟩, rfl⟩
  · rw [m.restrict_getD _ _ hx]
    by_cases hst : (m.vars.getD x default).isState = true
    · rw [if_pos hst]
    · rw [if_neg hst]; rfl
  · by_cases hst : (m.vars.getD x default).isState = true
    · rw [hst, Bool.true_or]
    · have hf : (m.vars.getD x default).isState = false := by simpa using hst
      rw [m.restrict_getD _ _ hx, if_neg hst, hf]; exact (Bool.false_or _).trans (beq_iff_eq.2 rfl)

end VB
