-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import VB.Proof.EvalReads

/-!
# P5 `SchedIndep`: any two topological orders agree

Evaluating the combinational items in any dependency-respecting order gives
the same environment. The argument is the usual one for commuting steps:
the first item of one order commutes past everything before it in the other
(`foldl_perm_comm`), and two items that neither depend on each other nor
write a common variable commute (`combStep_swap`).
-/

namespace VB

def Topo (m : Module) (kd : Nat → Nat → Array Nat) (c : Array CombItem) : Prop :=
  ∀ i j (hi : i < c.size) (hj : j < c.size), i ≠ j → c[i].dependsOn m kd c[j] → j < i

def PermOf (c c' : Array CombItem) : Prop :=
  c.size = c'.size ∧ ∃ σ : Fin c'.size → Fin c.size, Bijective σ ∧ ∀ i, c'[i] = c[σ i]

def SingleWriter (c : Array CombItem) : Prop :=
  ∀ x i j (hi : i < c.size) (hj : j < c.size), x ∈ c[i].writes → x ∈ c[j].writes → i = j

/-! ### Folds over permutations of commuting steps -/

theorem foldl_move {α β : Type} (s : β → α → β) (t : α) (A : List α)
    (hsw : ∀ u ∈ A, ∀ x, s (s x u) t = s (s x t) u) :
    ∀ (B : List α) (x : β), (A ++ t :: B).foldl s x = (t :: (A ++ B)).foldl s x := by
  induction A with
  | nil => intro B x; rfl
  | cons u A ih =>
      intro B x
      simp only [List.cons_append, List.foldl_cons]
      rw [ih (fun v hv => hsw v (by simp [hv])) B (s x u)]
      simp only [List.foldl_cons]
      rw [hsw u (by simp)]

/-- Two duplicate-free orders of the same items, both free of "earlier item
    depends on later item", fold to the same result when independent steps
    commute. -/
theorem foldl_perm_comm {α β : Type} (s : β → α → β) (Dep : α → α → Prop) (V : α → Prop)
    (hsw : ∀ a b, V a → V b → a ≠ b → ¬ Dep a b → ¬ Dep b a → ∀ x, s (s x a) b = s (s x b) a) :
    ∀ (L2 L1 : List α) (x : β), (∀ a ∈ L1, V a) → L1.Nodup → L1.Perm L2 →
      L1.Pairwise (fun a b => ¬ Dep a b) → L2.Pairwise (fun a b => ¬ Dep a b) →
      L1.foldl s x = L2.foldl s x := by
  intro L2
  induction L2 with
  | nil =>
      intro L1 x _ _ hp _ _
      rw [List.Perm.eq_nil hp]
  | cons t L2 ih =>
      intro L1 x hV hnd hp hp1 hp2
      have ht : t ∈ L1 := hp.symm.subset (List.mem_cons_self)
      obtain ⟨A, B, rfl⟩ := List.append_of_mem ht
      have hAB : (A ++ B).Perm L2 := by
        exact List.Perm.cons_inv (List.perm_middle.symm.trans hp)
      have hnd' : t ∉ A ∧ (A ++ B).Nodup := by
        have h := hnd
        have hperm : (A ++ t :: B).Perm (t :: (A ++ B)) := List.perm_middle
        have := hperm.nodup_iff.mp h
        exact ⟨fun hh => (List.nodup_cons.mp this).1 (List.mem_append_left _ hh),
          (List.nodup_cons.mp this).2⟩
      have hcomm : ∀ u ∈ A, ∀ y, s (s y u) t = s (s y t) u := by
        intro u hu y
        have hut : u ≠ t := fun h => hnd'.1 (h ▸ hu)
        -- u comes before t in L1
        have h1 : ¬ Dep u t := by
          have := List.pairwise_append.mp hp1
          exact this.2.2 u hu t (by simp)
        have hu2 : u ∈ L2 := hAB.subset (List.mem_append_left _ hu)
        have h2 : ¬ Dep t u := by
          have := List.pairwise_cons.mp hp2
          exact this.1 u hu2
        exact hsw u t (hV u (by simp [hu])) (hV t (by simp)) hut h1 h2 y
      rw [foldl_move s t A hcomm B x]
      simp only [List.foldl_cons]
      apply ih (A ++ B) (s x t) (fun a ha => hV a (by simp at ha ⊢; grind)) hnd'.2 hAB
      · exact List.Pairwise.sublist (by
          have : (A ++ B).Sublist (A ++ t :: B) := List.Sublist.append_left (List.sublist_cons_self t B) A
          exact this) hp1
      · exact (List.pairwise_cons.mp hp2).2

/-! ### Sizes and extensionality of environments -/

theorem Env.ext_getD (ρ ρ' : Env) (hs : ρ.size = ρ'.size)
    (h : ∀ y, ρ.getD y default = ρ'.getD y default) : ρ = ρ' := by
  apply Array.ext hs
  intro i h1 h2
  have := h i
  rwa [Array.getD_of_lt' _ _ _ h1, Array.getD_of_lt' _ _ _ h2] at this

theorem Loc.writeEnv_size {w : Nat} (x : BitVec w) (l : Loc) (ρ : Env) :
    (l.writeEnv x ρ).size = ρ.size := by
  cases l <;> simp [Loc.writeEnv]

theorem Stmt.exec_cur_size (μ : Mems) (s : Stmt) (cur : Env) (pend : Env × Mems) :
    (s.exec μ cur pend).1.size = cur.size := by
  induction s generalizing cur pend with
  | skip => rfl
  | seq a b iha ihb => simp only [Stmt.exec]; rw [ihb, iha]
  | ite c t e iht ihe =>
      simp only [Stmt.exec]; split
      · exact iht _ _
      · exact ihe _ _
  | assign nb lv e =>
      cases nb with
      | false => simp only [Stmt.exec]; exact Loc.writeEnv_size _ _ _
      | true => rfl

theorem reset_size (ws : List Nat) : ∀ ρ : Env,
    (ws.foldl (fun ρ x => ρ.modify x fun v => Val.zero v.w) ρ).size = ρ.size := by
  induction ws with
  | nil => intro ρ; rfl
  | cons x ws ih => intro ρ; rw [List.foldl_cons, ih]; simp

theorem Module.combStep_size (m : Module) (μ : Mems) (kout : Nat → Array Val → Array Val)
    (it : CombItem) (ρ : Env) : (m.combStep μ kout ρ it).size = ρ.size := by
  cases it with
  | assign lv e => exact Loc.writeEnv_size _ _ _
  | proc ws body =>
      simp only [Module.combStep]
      rw [Stmt.exec_cur_size, reset_size]
  | instOut k j lv => exact Loc.writeEnv_size _ _ _

/-! ### Independent items commute -/

theorem Module.combStep_swap (m : Module) (kd : Nat → Nat → Array Nat) (μ : Mems)
    (kout : Nat → Array Val → Array Val) (a b : CombItem) (hwa : a.WF) (hwb : b.WF)
    (hk : KoutRespects kd kout) (hdis : ∀ x, x ∈ a.writes → x ∉ b.writes)
    (hab : ¬ a.dependsOn m kd b) (hba : ¬ b.dependsOn m kd a) (ρ : Env) :
    m.combStep μ kout (m.combStep μ kout ρ a) b = m.combStep μ kout (m.combStep μ kout ρ b) a := by
  apply Env.ext_getD
  · rw [Module.combStep_size, Module.combStep_size, Module.combStep_size, Module.combStep_size]
  intro y
  by_cases hya : y ∈ a.writes
  · have hyb : y ∉ b.writes := hdis y hya
    rw [m.combStep_frame μ kout b _ y hwb hyb]
    refine (m.combStep_congr kd μ kout a ρ (m.combStep μ kout ρ b) hwa hk ?_ y hya)
    intro x hx
    have hxb : x ∉ b.writes := by
      rcases List.mem_append.mp hx with h1 | h1
      · exact fun hh => hab ⟨x, h1, hh⟩
      · exact hdis x h1
    exact (m.combStep_frame μ kout b ρ x hwb hxb).symm
  · by_cases hyb : y ∈ b.writes
    · rw [m.combStep_frame μ kout a _ y hwa hya]
      refine (m.combStep_congr kd μ kout b (m.combStep μ kout ρ a) ρ hwb hk ?_ y hyb)
      intro x hx
      have hxa : x ∉ a.writes := by
        rcases List.mem_append.mp hx with h1 | h1
        · exact fun hh => hba ⟨x, h1, hh⟩
        · exact fun hh => hdis x hh h1
      exact (m.combStep_frame μ kout a ρ x hwa hxa)
    · rw [m.combStep_frame μ kout b _ y hwb hyb, m.combStep_frame μ kout a _ y hwa hya,
        m.combStep_frame μ kout a _ y hwa hya, m.combStep_frame μ kout b _ y hwb hyb]

/-! ### The theorem -/

theorem evalComb_perm (m : Module) (c : Array CombItem) (kd : Nat → Nat → Array Nat)
    (kout : Nat → Array Val → Array Val) (μ : Mems) (ρ : Env)
    (hp : PermOf m.comb c) (h₁ : Topo m kd m.comb) (h₂ : Topo m kd c)
    (hw : SingleWriter m.comb) (hk : KoutRespects kd kout)
    (hwf : ∀ it ∈ m.comb, it.WF) :
    m.evalComb μ kout ρ = ({ m with comb := c } : Module).evalComb μ kout ρ := by
  obtain ⟨hs, σ, hσ, hc⟩ := hp
  let n := m.comb.size
  let σ' : Nat → Nat := fun p => if h : p < c.size then (σ ⟨p, h⟩).1 else 0
  let step : Env → Nat → Env := fun ρ i => m.combStep μ kout ρ m.comb[i]!
  let Dep : Nat → Nat → Prop := fun i j => (m.comb[i]!).dependsOn m kd (m.comb[j]!)
  have hσ'lt : ∀ p, p < c.size → σ' p < n := by
    intro p hp; simp only [σ', dif_pos hp]; exact (σ ⟨p, hp⟩).2
  have hLHS : m.evalComb μ kout ρ = (List.range n).foldl step ρ := by
    unfold Module.evalComb
    rw [← Array.foldl_toList]
    have : m.comb.toList = (List.range n).map (fun i => m.comb[i]!) := by
      apply List.ext_getElem
      · simp [n]
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_range, Array.getElem_toList]
        rw [getElem!_pos m.comb i (by simpa using h1)]
    rw [this, List.foldl_map]
  have hRHS : ({ m with comb := c } : Module).evalComb μ kout ρ =
      ((List.range n).map σ').foldl step ρ := by
    unfold Module.evalComb
    rw [← Array.foldl_toList]
    have : c.toList = ((List.range n).map σ').map (fun i => m.comb[i]!) := by
      apply List.ext_getElem
      · simp [n, hs]
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_range, Array.getElem_toList]
        have hic : i < c.size := by simpa using h1
        have : σ' i = (σ ⟨i, hic⟩).1 := by simp only [σ', dif_pos hic]
        rw [this, getElem!_pos m.comb _ (σ ⟨i, hic⟩).2]
        exact hc ⟨i, hic⟩
    rw [this, List.foldl_map]
    rfl
  rw [hLHS, hRHS]
  have hnd1 : (List.range n).Nodup := List.nodup_range
  have hinj : ∀ p q, p < c.size → q < c.size → σ' p = σ' q → p = q := by
    intro p q hp hq h
    have h' : σ ⟨p, hp⟩ = σ ⟨q, hq⟩ := Fin.ext (by simpa [σ', dif_pos hp, dif_pos hq] using h)
    exact Fin.mk.inj (hσ.1 h')
  have hlen : ((List.range n).map σ').length = c.size := by simp [n, hs]
  have hnd2 : ((List.range n).map σ').Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij heq
    simp only [List.getElem_map, List.getElem_range] at heq
    have := hinj i j (by omega) (by omega) heq
    omega
  have hperm : (List.range n).Perm ((List.range n).map σ') := by
    rw [List.perm_iff_count]
    intro a
    rw [hnd1.count, hnd2.count]
    have hmem : a ∈ List.range n ↔ a ∈ (List.range n).map σ' := by
      constructor
      · intro ha
        have ha' : a < n := by simpa using ha
        obtain ⟨q, hq⟩ := hσ.2 ⟨a, ha'⟩
        simp only [List.mem_map, List.mem_range]
        refine ⟨q.1, by omega, ?_⟩
        have : σ' q.1 = (σ ⟨q.1, q.2⟩).1 := by simp only [σ', dif_pos q.2]
        rw [this]
        exact congrArg Fin.val hq
      · intro ha
        obtain ⟨p, hp', rfl⟩ := List.mem_map.mp ha
        have : p < c.size := by simp at hp'; omega
        simpa using hσ'lt p this
    by_cases ha : a ∈ List.range n
    · rw [if_pos ha, if_pos (hmem.mp ha)]
    · rw [if_neg ha, if_neg (fun h => ha (hmem.mpr h))]
  have hdisj : ∀ i j, i < n → j < n → i ≠ j → ∀ x, x ∈ (m.comb[i]!).writes → x ∉ (m.comb[j]!).writes := by
    intro i j hi hj hij x hx hx'
    rw [getElem!_pos m.comb i hi] at hx
    rw [getElem!_pos m.comb j hj] at hx'
    exact hij (hw x i j hi hj hx hx')
  have hsw : ∀ a b : Nat, a < n → b < n → a ≠ b → ¬ Dep a b → ¬ Dep b a →
      ∀ x, step (step x a) b = step (step x b) a := by
    intro a b ha hb hab hDab hDba x
    simp only [step]
    apply m.combStep_swap kd μ kout _ _ _ _ hk (hdisj a b ha hb hab) hDab hDba
    · rw [getElem!_pos m.comb a ha]; exact hwf _ (Array.getElem_mem ha)
    · rw [getElem!_pos m.comb b hb]; exact hwf _ (Array.getElem_mem hb)
  refine foldl_perm_comm step Dep (fun i => i < n) hsw _ _ ρ (fun a ha => by simpa using ha) hnd1 hperm ?_ ?_
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij hdep
    simp only [List.getElem_range] at hdep
    have hi' : i < m.comb.size := by simpa [n] using hi
    have hj' : j < m.comb.size := by simpa [n] using hj
    simp only [Dep] at hdep
    rw [getElem!_pos m.comb i hi', getElem!_pos m.comb j hj'] at hdep
    have := h₁ i j hi' hj' (by omega) hdep
    omega
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij hdep
    simp only [List.getElem_map, List.getElem_range] at hdep
    have hi' : i < c.size := by omega
    have hj' : j < c.size := by omega
    simp only [Dep] at hdep
    have e1 : σ' i = (σ ⟨i, hi'⟩).1 := by simp only [σ', dif_pos hi']
    have e2 : σ' j = (σ ⟨j, hj'⟩).1 := by simp only [σ', dif_pos hj']
    have h3 : c[i] = m.comb[(σ ⟨i, hi'⟩).1]'(σ ⟨i, hi'⟩).2 := hc ⟨i, hi'⟩
    have h4 : c[j] = m.comb[(σ ⟨j, hj'⟩).1]'(σ ⟨j, hj'⟩).2 := hc ⟨j, hj'⟩
    rw [e1, e2, getElem!_pos m.comb _ (σ ⟨i, hi'⟩).2, getElem!_pos m.comb _ (σ ⟨j, hj'⟩).2,
      ← h3, ← h4] at hdep
    have := h₂ i j hi' hj' (by omega) hdep
    omega

end VB
