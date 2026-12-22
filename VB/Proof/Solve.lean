import VB.Proof.OutDeps
import VB.Proof.WellShaped

/-!
# Solutions of a combinational item list (for P7c)

For a `SingleWriter`, `Topo` list of items, the environment that evaluation
produces is characterised as the unique *solution*: every variable no item
writes keeps its initial value, and every written variable equals its item
evaluated on the solution with that item's own written variables reset to
their initial values (an item reading its own target sees the initial value).
Two solutions of the same list are equal (`sol_unique`), and evaluation yields
one (`sol_eval`).
-/

namespace VB

/-- Reset the variables `W` of `ρ` to their values in `ρ0`. -/
def rstEnv (W : List VarId) (ρ0 ρ : Env) : Env :=
  W.foldl (fun ρ y => ρ.set! y (ρ0.getD y default)) ρ

theorem rstEnv_size (W : List VarId) (ρ0 : Env) : ∀ ρ : Env, (rstEnv W ρ0 ρ).size = ρ.size := by
  induction W with
  | nil => intro ρ; rfl
  | cons y W ih => intro ρ; unfold rstEnv at *; rw [List.foldl_cons, ih]; simp

theorem rstEnv_getD (W : List VarId) (ρ0 : Env) :
    ∀ (ρ : Env), (∀ w ∈ W, w < ρ.size) → ∀ y,
      (rstEnv W ρ0 ρ).getD y default = if y ∈ W then ρ0.getD y default else ρ.getD y default := by
  induction W with
  | nil => intro ρ _ y; simp [rstEnv]
  | cons x W ih =>
      intro ρ hW y
      unfold rstEnv at *
      rw [List.foldl_cons]
      have hx : x < ρ.size := hW x (by simp)
      have h1 := ih (ρ.set! x (ρ0.getD x default)) (fun w hw => by simpa using hW w (by simp [hw])) y
      rw [h1, Array.getD_set!' _ _ _ _ _ hx]
      by_cases hxy : x = y
      · subst hxy; simp
      · by_cases hy : y ∈ W <;> simp [hxy, hy, Ne.symm hxy]

theorem rstEnv_envOK (m : Module) (W : List VarId) (ρ0 ρ : Env) (h0 : m.envOK ρ0) (h : m.envOK ρ)
    (hW : ∀ w ∈ W, w < m.vars.size) : m.envOK (rstEnv W ρ0 ρ) := by
  have hs : ∀ ρ : Env, ρ.size = m.vars.size → (rstEnv W ρ0 ρ).size = m.vars.size := by
    intro ρ hρ; rw [rstEnv_size, hρ]
  refine ⟨hs ρ h.1, fun j hj => ?_⟩
  have hj' : j < m.vars.size := by rw [← hs ρ h.1]; exact hj
  rw [← Array.getD_of_lt' _ _ default hj]
  rw [rstEnv_getD W ρ0 ρ (fun w hw => by rw [h.1]; exact hW w hw)]
  have hjρ : j < ρ.size := by rw [h.1]; exact hj'
  have hj0 : j < ρ0.size := by rw [h0.1]; exact hj'
  split
  · exact h0.2 j hj0
  · exact h.2 j hjρ

/-- `ρ` solves the items `c` from the initial environment `ρ0`. -/
def Sol (m : Module) (kd : Nat → Nat → Array Nat) (kout : Nat → Array Val → Array Val)
    (μ : Mems) (c : Array CombItem) (ρ0 ρ : Env) : Prop :=
  m.envOK ρ ∧
  (∀ y, (∀ i (hi : i < c.size), y ∉ c[i].writes) → ρ.getD y default = ρ0.getD y default) ∧
  ∀ i (hi : i < c.size), ∀ x ∈ c[i].writes,
    ρ.getD x default = (m.combStep μ kout (rstEnv c[i].writes ρ0 ρ) c[i]).getD x default

/-- What `Sol` needs of the items. -/
structure SolOK (m : Module) (kd : Nat → Nat → Array Nat) (kout : Nat → Array Val → Array Val)
    (c : Array CombItem) : Prop where
  sw : SingleWriter c
  topo : Topo m kd c
  wf : ∀ it ∈ c, it.WF
  rng : ∀ it ∈ c, ∀ y ∈ it.writes, y < m.vars.size
  hk : KoutRespects kd kout

theorem sol_eval_aux (m : Module) (kd : Nat → Nat → Array Nat) (kout : Nat → Array Val → Array Val)
    (μ : Mems) (c : Array CombItem) (h : SolOK m kd kout c) (ρ0 : Env) (h0 : m.envOK ρ0) :
    ∀ t (ht : t ≤ c.size),
      m.envOK ((c.toList.take t).foldl (m.combStep μ kout) ρ0) ∧
      (∀ y, (∀ i (hi : i < t), y ∉ (c[i]'(by omega)).writes) →
        ((c.toList.take t).foldl (m.combStep μ kout) ρ0).getD y default = ρ0.getD y default) ∧
      ∀ i (hi : i < t), ∀ x ∈ (c[i]'(by omega)).writes,
        ((c.toList.take t).foldl (m.combStep μ kout) ρ0).getD x default =
          (m.combStep μ kout (rstEnv (c[i]'(by omega)).writes ρ0
            ((c.toList.take t).foldl (m.combStep μ kout) ρ0)) (c[i]'(by omega))).getD x default := by
  intro t
  induction t with
  | zero => intro _; exact ⟨h0, fun y _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ t ih =>
      intro ht
      obtain ⟨ihE, ih1, ih2⟩ := ih (by omega)
      generalize hρ : (c.toList.take t).foldl (m.combStep μ kout) ρ0 = ρ at ihE ih1 ih2
      have htc : t < c.size := by omega
      have hct : c.toList.take (t + 1) = c.toList.take t ++ [c[t]] := by
        rw [List.take_add_one]; simp [htc]
      rw [hct, List.foldl_append, hρ]
      simp only [List.foldl_cons, List.foldl_nil]
      have hwf : (c[t]).WF := h.wf _ (Array.getElem_mem htc)
      have hrng : ∀ y ∈ (c[t]).writes, y < m.vars.size := h.rng _ (Array.getElem_mem htc)
      have hfr : ∀ y, y ∉ (c[t]).writes →
          (m.combStep μ kout ρ c[t]).getD y default = ρ.getD y default :=
        fun y hy => m.combStep_frame μ kout c[t] ρ y hwf hy
      have hsw : ∀ i (hi : i < t), ∀ y ∈ (c[i]'(by omega)).writes, y ∉ (c[t]).writes :=
        fun i hi y hy hy' => by
          have := h.sw y i t (by omega) htc hy hy'
          omega
      refine ⟨m.combStep_envOK μ kout _ ρ ihE, ?_, ?_⟩
      · intro y hy
        have hyt : y ∉ (c[t]).writes := hy t (by omega)
        rw [hfr y hyt]
        exact ih1 y (fun i hi => hy i (by omega))
      · intro i hi x hx
        by_cases hit : i = t
        · subst hit
          have hx0 : ρ.getD x default = ρ0.getD x default := ih1 x (fun j hj hxj =>
            hsw j hj x hxj hx)
          have hrst : ∀ y, (rstEnv (c[i]).writes ρ0 (m.combStep μ kout ρ c[i])).getD y default =
              if y ∈ (c[i]).writes then ρ0.getD y default else ρ.getD y default := by
            intro y
            rw [rstEnv_getD _ _ _ (fun w hw => by
              rw [(m.combStep_envOK μ kout c[i] ρ ihE).1]; exact hrng w hw)]
            by_cases hy : y ∈ (c[i]).writes
            · simp [hy]
            · simp [hy, hfr y hy]
          symm
          apply m.combStep_congr' kd μ kout c[i] _ ρ hwf h.hk
          · intro y hy
            rw [hrst y]
            by_cases hyw : y ∈ (c[i]).writes
            · rw [if_pos hyw]
              exact (ih1 y (fun j hj hyj => hsw j hj y hyj hyw)).symm
            · rw [if_neg hyw]
          · intro y hy
            rw [hrst y, if_pos hy]
            exact (envOK_width_eq m ρ0 ρ h0 ihE y)
          · exact hx
          · rw [hrst x, if_pos hx, hx0]
        · have hit' : i < t := by omega
          have hnw : x ∉ (c[t]).writes := hsw i hit' x hx
          rw [hfr x hnw]
          rw [ih2 i hit' x hx]
          apply m.combStep_congr' kd μ kout c[i] _ _ (h.wf _ (Array.getElem_mem (by omega))) h.hk
          · intro y hy
            rw [rstEnv_getD _ _ _ (fun w hw => by rw [ihE.1]; exact h.rng _ (Array.getElem_mem (by omega)) w hw),
              rstEnv_getD _ _ _ (fun w hw => by
                rw [(m.combStep_envOK μ kout c[t] ρ ihE).1]; exact h.rng _ (Array.getElem_mem (by omega)) w hw)]
            by_cases hyw : y ∈ (c[i]).writes
            · rw [if_pos hyw, if_pos hyw]
            · rw [if_neg hyw, if_neg hyw]
              have hyt : y ∉ (c[t]).writes := by
                intro hyt
                have := h.topo i t (by omega) htc hit ⟨y, hy, hyt⟩
                omega
              exact (hfr y hyt).symm
          · intro y hy
            rw [rstEnv_getD _ _ _ (fun w hw => by rw [ihE.1]; exact h.rng _ (Array.getElem_mem (by omega)) w hw),
              rstEnv_getD _ _ _ (fun w hw => by
                rw [(m.combStep_envOK μ kout c[t] ρ ihE).1]; exact h.rng _ (Array.getElem_mem (by omega)) w hw),
              if_pos hy, if_pos hy]
          · exact hx
          · rw [rstEnv_getD _ _ _ (fun w hw => by rw [ihE.1]; exact h.rng _ (Array.getElem_mem (by omega)) w hw),
              rstEnv_getD _ _ _ (fun w hw => by
                rw [(m.combStep_envOK μ kout c[t] ρ ihE).1]; exact h.rng _ (Array.getElem_mem (by omega)) w hw),
              if_pos hx, if_pos hx]

theorem sol_eval (m : Module) (kd : Nat → Nat → Array Nat) (kout : Nat → Array Val → Array Val)
    (μ : Mems) (c : Array CombItem) (h : SolOK m kd kout c) (ρ0 : Env) (h0 : m.envOK ρ0) :
    Sol m kd kout μ c ρ0 (c.foldl (m.combStep μ kout) ρ0) := by
  have := sol_eval_aux m kd kout μ c h ρ0 h0 c.size (Nat.le_refl _)
  rw [List.take_of_length_le (by simp), Array.foldl_toList] at this
  exact this

theorem sol_unique (m : Module) (kd : Nat → Nat → Array Nat) (kout : Nat → Array Val → Array Val)
    (μ : Mems) (c : Array CombItem) (h : SolOK m kd kout c) (ρ0 ρ1 ρ2 : Env)
    (h0 : m.envOK ρ0) (s1 : Sol m kd kout μ c ρ0 ρ1) (s2 : Sol m kd kout μ c ρ0 ρ2) :
    ρ1 = ρ2 := by
  obtain ⟨e1, a1, b1⟩ := s1
  obtain ⟨e2, a2, b2⟩ := s2
  have key : ∀ t (ht : t ≤ c.size), ∀ i (hi : i < t), ∀ x ∈ (c[i]'(by omega)).writes,
      ρ1.getD x default = ρ2.getD x default := by
    intro t
    induction t with
    | zero => intro _ i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ t ih =>
        intro ht i hi x hx
        by_cases hit : i < t
        · exact ih (by omega) i hit x hx
        · have hit' : i = t := by omega
          subst hit'
          have hi' : i < c.size := by omega
          have hrng := h.rng _ (Array.getElem_mem hi')
          rw [b1 i hi' x hx, b2 i hi' x hx]
          apply m.combStep_congr' kd μ kout c[i] _ _ (h.wf _ (Array.getElem_mem hi')) h.hk
          · intro y hy
            rw [rstEnv_getD _ _ _ (fun w hw => by rw [e1.1]; exact hrng w hw),
              rstEnv_getD _ _ _ (fun w hw => by rw [e2.1]; exact hrng w hw)]
            by_cases hyw : y ∈ (c[i]).writes
            · rw [if_pos hyw, if_pos hyw]
            · rw [if_neg hyw, if_neg hyw]
              by_cases hyj : ∃ j, ∃ hj : j < c.size, y ∈ (c[j]).writes
              · obtain ⟨j, hj, hyj⟩ := hyj
                have hji : j ≠ i := fun hh => hyw (hh ▸ hyj)
                have := h.topo i j hi' hj (Ne.symm hji) ⟨y, hy, hyj⟩
                exact ih (by omega) j (by omega) y hyj
              · have hn : ∀ j (hj : j < c.size), y ∉ c[j].writes := fun j hj hh => hyj ⟨j, hj, hh⟩
                rw [a1 y hn, a2 y hn]
          · intro y hy
            rw [rstEnv_getD _ _ _ (fun w hw => by rw [e1.1]; exact hrng w hw),
              rstEnv_getD _ _ _ (fun w hw => by rw [e2.1]; exact hrng w hw), if_pos hy, if_pos hy]
          · exact hx
          · rw [rstEnv_getD _ _ _ (fun w hw => by rw [e1.1]; exact hrng w hw),
              rstEnv_getD _ _ _ (fun w hw => by rw [e2.1]; exact hrng w hw), if_pos hx, if_pos hx]
  apply Env.ext_getD
  · rw [e1.1, e2.1]
  · intro y
    by_cases hyj : ∃ j, ∃ hj : j < c.size, y ∈ (c[j]).writes
    · obtain ⟨j, hj, hyj⟩ := hyj
      exact key c.size (Nat.le_refl _) j hj y hyj
    · have hn : ∀ j (hj : j < c.size), y ∉ c[j].writes := fun j hj hh => hyj ⟨j, hj, hh⟩
      rw [a1 y hn, a2 y hn]

end VB
