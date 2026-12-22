-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import VB.Proof.SchedIndep
import VB.Proof.WellShaped

/-!
# P6 `OutDeps`: dependency summaries are sound

`outDeps` computes, for every variable, a bit set of the inputs it can depend
on, propagating through the items in schedule order. The invariant
(`DI`): the values of two environments agree at every variable whose
bit set the two input vectors agree on.
-/

namespace VB

theorem Array.getD_set!' {α : Type} (a : Array α) (i : Nat) (v : α) (j : Nat) (d : α)
    (hi : i < a.size) : (a.set! i v).getD j d = if i = j then v else a.getD j d := by
  rw [Array.set!_eq_setIfInBounds]
  by_cases hj : j < a.size
  · rw [Array.getD_of_lt' _ _ _ (by simpa using hj), Array.getElem_setIfInBounds]
    · by_cases h : i = j
      · subst h; simp
      · simp [h, Array.getD_of_lt' a j d hj]
    · exact hj
  · rw [Array.getD_of_ge _ _ _ (by simpa using hj), Array.getD_of_ge _ _ _ hj]
    rw [if_neg (by omega)]

theorem bitsOf_mem (x p : Nat) : p ∈ bitsOf x ↔ x.testBit p = true := by
  unfold bitsOf
  simp only [List.mem_toArray, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have h1 : x ≠ 0 := by
      intro hx; subst hx; simp at h
    have h2 : 2 ^ p ≤ x := Nat.ge_two_pow_of_testBit h
    have := (Nat.le_log2 h1).mpr h2
    omega

/-- Two input vectors agree on every input in the bit set `b`. -/
def Agr (i i' : Array Val) (b : Nat) : Prop :=
  ∀ p, b.testBit p = true → i.getD p default = i'.getD p default

theorem Agr.or_left {i i' : Array Val} {b c : Nat} (h : Agr i i' (b ||| c)) : Agr i i' b :=
  fun p hp => h p (by simp [Nat.testBit_or, hp])

theorem Agr.or_right {i i' : Array Val} {b c : Nat} (h : Agr i i' (b ||| c)) : Agr i i' c :=
  fun p hp => h p (by simp [Nat.testBit_or, hp])

theorem Agr.zero (i i' : Array Val) : Agr i i' 0 := fun p hp => by simp at hp

theorem Agr.of_or_fold {i i' : Array Val} (dep : Array Nat) (L : List VarId) :
    ∀ acc, Agr i i' (L.foldl (fun acc x => acc ||| dep.getD x 0) acc) →
      Agr i i' acc ∧ ∀ y ∈ L, Agr i i' (dep.getD y 0) := by
  induction L with
  | nil => intro acc h; exact ⟨h, by simp⟩
  | cons x L ih =>
      intro acc h
      rw [List.foldl_cons] at h
      obtain ⟨h1, h2⟩ := ih _ h
      refine ⟨h1.or_left, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h1.or_right
      · exact h2 y hy

theorem depAdd_fold (d : Nat) (ws : List VarId) :
    ∀ (dep : Array Nat) (y : Nat),
      (ws.foldl (depAdd d) dep).size = dep.size ∧
      (ws.foldl (depAdd d) dep).getD y 0 =
        if y ∈ ws ∧ y < dep.size then dep.getD y 0 ||| d else dep.getD y 0 := by
  induction ws with
  | nil => intro dep y; simp
  | cons x ws ih =>
      intro dep y
      rw [List.foldl_cons]
      by_cases hx : x < dep.size
      · have hstep : depAdd d dep x = dep.set! x (dep[x]! ||| d) := by simp [depAdd, hx]
        have hsz : (depAdd d dep x).size = dep.size := by rw [hstep]; simp
        obtain ⟨h1, h2⟩ := ih (depAdd d dep x) y
        refine ⟨by rw [h1, hsz], ?_⟩
        rw [h2, hsz, hstep, Array.getD_set!' _ _ _ _ _ hx]
        have hget : dep[x]! = dep.getD x 0 := by
          rw [getElem!_pos dep x hx, Array.getD_of_lt' _ _ _ hx]
        rw [hget]
        by_cases hxy : x = y
        · subst hxy
          by_cases hy : x ∈ ws
          · simp [hx, hy, Nat.or_assoc]
          · simp [hx, hy]
        · by_cases hy : y ∈ ws <;> simp [hxy, hy, hx, Ne.symm hxy]
      · have hstep : depAdd d dep x = dep := by simp [depAdd, hx]
        rw [hstep]
        obtain ⟨h1, h2⟩ := ih dep y
        refine ⟨h1, ?_⟩
        rw [h2]
        by_cases hxy : x = y
        · subst hxy; simp [hx]
        · by_cases hy : y ∈ ws <;> simp [hxy, Ne.symm hxy, hy]

/-- The invariant: both environments are well-shaped, and every variable whose
    bit set the input vectors agree on has the same value in both. -/
def DI (m : Module) (i i' : Array Val) (dep : Array Nat) (ρ ρ' : Env) : Prop :=
  m.envOK ρ ∧ m.envOK ρ' ∧ dep.size = m.vars.size ∧
    ∀ x, Agr i i' (dep.getD x 0) → ρ.getD x default = ρ'.getD x default

theorem envOK_width_eq (m : Module) (ρ ρ' : Env) (h : m.envOK ρ) (h' : m.envOK ρ') (y : Nat) :
    (ρ.getD y default).w = (ρ'.getD y default).w := by
  by_cases hy : y < ρ.size
  · have hy' : y < ρ'.size := by rw [h'.1, ← h.1]; exact hy
    rw [Array.getD_of_lt' _ _ _ hy, Array.getD_of_lt' _ _ _ hy', h.2 y hy, h'.2 y hy']
  · have hy' : ¬ y < ρ'.size := by rw [h'.1, ← h.1]; exact hy
    rw [Array.getD_of_ge _ _ _ hy, Array.getD_of_ge _ _ _ hy']

theorem envOK_out_eq (m : Module) (ρ ρ' : Env) (h : m.envOK ρ) (h' : m.envOK ρ') (y : Nat)
    (hy : ¬ y < m.vars.size) : ρ.getD y default = ρ'.getD y default := by
  rw [Array.getD_of_ge _ _ _ (by rw [h.1]; exact hy), Array.getD_of_ge _ _ _ (by rw [h'.1]; exact hy)]

theorem DI.step (m : Module) (kd : Nat → Nat → Array Nat) (μ : Mems)
    (kout : Nat → Array Val → Array Val) (hk : KoutRespects kd kout) (i i' : Array Val)
    (it : CombItem) (hwf : it.WF) (dep : Array Nat) (ρ ρ' : Env) (h : DI m i i' dep ρ ρ') :
    DI m i i' (depItem m kd dep it) (m.combStep μ kout ρ it) (m.combStep μ kout ρ' it) := by
  obtain ⟨hρ, hρ', hsz, hag⟩ := h
  have hρ1 := m.combStep_envOK μ kout it ρ hρ
  have hρ2 := m.combStep_envOK μ kout it ρ' hρ'
  have hsz' : (depItem m kd dep it).size = m.vars.size := by
    unfold depItem
    rw [(depAdd_fold _ _ dep 0).1, hsz]
  refine ⟨hρ1, hρ2, hsz', ?_⟩
  intro x hx
  by_cases hxs : x < m.vars.size
  · by_cases hxw : x ∈ it.writes
    · unfold depItem at hx
      rw [(depAdd_fold _ _ dep x).2, if_pos ⟨hxw, by rw [hsz]; exact hxs⟩] at hx
      have hd := hx.or_right
      have hx1 := hx.or_left
      have hr : ∀ y ∈ it.readsWith m kd, ρ.getD y default = ρ'.getD y default :=
        fun y hy => hag y ((Agr.of_or_fold dep _ 0 hd).2 y hy)
      exact m.combStep_congr' kd μ kout it ρ ρ' hwf hk hr
        (fun y _ => envOK_width_eq m ρ ρ' hρ hρ' y) x hxw (hag x hx1)
    · unfold depItem at hx
      rw [(depAdd_fold _ _ dep x).2, if_neg (fun hh => hxw hh.1)] at hx
      rw [m.combStep_frame μ kout it ρ x hwf hxw, m.combStep_frame μ kout it ρ' x hwf hxw]
      exact hag x hx
  · exact envOK_out_eq m _ _ hρ1 hρ2 x hxs

theorem DI.fold (m : Module) (kd : Nat → Nat → Array Nat) (μ : Mems)
    (kout : Nat → Array Val → Array Val) (hk : KoutRespects kd kout) (i i' : Array Val)
    (L : List CombItem) (hwf : ∀ it ∈ L, it.WF) :
    ∀ (dep : Array Nat) (ρ ρ' : Env), DI m i i' dep ρ ρ' →
      DI m i i' (L.foldl (depItem m kd) dep) (L.foldl (m.combStep μ kout) ρ)
        (L.foldl (m.combStep μ kout) ρ') := by
  induction L with
  | nil => intro dep ρ ρ' h; exact h
  | cons it L ih =>
      intro dep ρ ρ' h
      exact ih (fun it' h' => hwf it' (by simp [h'])) _ _ _
        (DI.step m kd μ kout hk i i' it (hwf it (by simp)) dep ρ ρ' h)

theorem Array.set!_of_ge {α : Type} (a : Array α) (i : Nat) (v : α) (h : ¬ i < a.size) :
    a.set! i v = a := by
  rw [Array.set!_eq_setIfInBounds]
  exact Array.setIfInBounds_eq_of_size_le (by omega)

theorem DI.init (m : Module) (s : FState) (i i' : Array Val) :
    ∀ k, DI m i i' ((List.range k).foldl (depInput m) (Array.replicate m.vars.size 0))
      ((List.range k).foldl (fun ρ j =>
        let x := m.inputs[j]!
        let w := (m.vars.getD x default).width
        ρ.set! x ⟨w, (i.getD j (Val.zero w)).get w⟩) (m.startBase s))
      ((List.range k).foldl (fun ρ j =>
        let x := m.inputs[j]!
        let w := (m.vars.getD x default).width
        ρ.set! x ⟨w, (i'.getD j (Val.zero w)).get w⟩) (m.startBase s)) := by
  intro k
  induction k with
  | zero =>
      refine ⟨m.startBase_envOK s, m.startBase_envOK s, by simp, ?_⟩
      intro x _; rfl
  | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      generalize (List.foldl (depInput m) (Array.replicate m.vars.size 0) (List.range k)) = dep at ih ⊢
      generalize (List.foldl (fun ρ j =>
        let x := m.inputs[j]!
        let w := (m.vars.getD x default).width
        ρ.set! x ⟨w, (i.getD j (Val.zero w)).get w⟩) (m.startBase s) (List.range k)) = ρ at ih ⊢
      generalize (List.foldl (fun ρ j =>
        let x := m.inputs[j]!
        let w := (m.vars.getD x default).width
        ρ.set! x ⟨w, (i'.getD j (Val.zero w)).get w⟩) (m.startBase s) (List.range k)) = ρ' at ih ⊢
      obtain ⟨hρ, hρ', hsz, hag⟩ := ih
      by_cases hx0 : m.inputs[k]! < m.vars.size
      · have hdep : depInput m dep k = dep.set! m.inputs[k]! (dep[m.inputs[k]!]! ||| (1 <<< k)) := by
          simp only [depInput]; rw [if_pos (by rw [hsz]; exact hx0)]
        refine ⟨m.envOK_set! _ _ _ rfl hρ, m.envOK_set! _ _ _ rfl hρ', by rw [hdep]; simpa using hsz, ?_⟩
        intro x hx
        have hρs : m.inputs[k]! < ρ.size := by rw [hρ.1]; exact hx0
        have hρs' : m.inputs[k]! < ρ'.size := by rw [hρ'.1]; exact hx0
        rw [Array.getD_set!' _ _ _ _ _ hρs, Array.getD_set!' _ _ _ _ _ hρs']
        by_cases hxx : m.inputs[k]! = x
        · rw [if_pos hxx, if_pos hxx]
          rw [hdep, Array.getD_set!' _ _ _ _ _ (by rw [hsz]; exact hx0), if_pos hxx] at hx
          have hk := hx.or_right k (by simp [Nat.testBit_shiftLeft])
          simp only [Val.mk.injEq, true_and]
          apply heq_of_eq
          rw [getD_zero_get i k, getD_zero_get i' k, hk]
        · rw [if_neg hxx, if_neg hxx]
          apply hag
          rw [hdep, Array.getD_set!' _ _ _ _ _ (by rw [hsz]; exact hx0), if_neg hxx] at hx
          exact hx
      · have hdep : depInput m dep k = dep := by
          simp only [depInput]; rw [if_neg (by rw [hsz]; exact hx0)]
        rw [hdep, Array.set!_of_ge _ _ _ (by rw [hρ.1]; exact hx0),
          Array.set!_of_ge _ _ _ (by rw [hρ'.1]; exact hx0)]
        exact ⟨hρ, hρ', hsz, hag⟩

theorem outDeps_sound (m : Module) (kd : Nat → Nat → Array Nat)
    (kout : Nat → Array Val → Array Val)
    (ht : Topo m kd m.comb) (hk : KoutRespects kd kout) (hwf : ∀ it ∈ m.comb, it.WF)
    (s : FState) (i i' : Array Val) (j : Nat)
    (hi : ∀ p ∈ (outDeps m kd).getD j #[], i.getD p default = i'.getD p default) :
    (m.readOuts (m.cycleEnv kout s i)).getD j default =
      (m.readOuts (m.cycleEnv kout s i')).getD j default := by
  have hdi := DI.fold m kd s.mems kout hk i i' m.comb.toList
    (fun it h => hwf it (Array.mem_toList_iff.mp h)) _ _ _ (DI.init m s i i' m.inputs.size)
  have hc : ∀ v, m.cycleEnv kout s v = m.comb.toList.foldl (m.combStep s.mems kout) (m.start s v) := by
    intro v
    unfold Module.cycleEnv Module.evalComb
    rw [Array.foldl_toList]
  rw [hc i, hc i']
  unfold Module.readOuts
  by_cases hj : j < m.outputs.size
  · have hjm : j < (m.outputs.map (fun x => ((m.comb.toList.foldl (m.combStep s.mems kout) (m.start s i)).getD x default))).size := by
      simpa using hj
    have hjm' : j < (m.outputs.map (fun x => ((m.comb.toList.foldl (m.combStep s.mems kout) (m.start s i')).getD x default))).size := by
      simpa using hj
    rw [Array.getD_of_lt' _ _ _ hjm, Array.getD_of_lt' _ _ _ hjm']
    simp only [Array.getElem_map]
    apply hdi.2.2.2
    intro p hp
    apply hi p
    have : (outDeps m kd).getD j #[] = bitsOf ((m.comb.foldl (depItem m kd)
        ((List.range m.inputs.size).foldl (depInput m) (Array.replicate m.vars.size 0))).getD m.outputs[j] 0) := by
      unfold outDeps
      rw [Array.getD_of_lt' _ _ _ (by simpa using hj)]
      simp only [Array.getElem_map]
    rw [this, bitsOf_mem]
    rw [← Array.foldl_toList]
    exact hp
  · rw [Array.getD_of_ge _ _ _ (by simpa using hj), Array.getD_of_ge _ _ _ (by simpa using hj)]

end VB
