-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import VB.Proof.OptExpr
import VB.Proof.WfCheck
import VB.Proof.Solve

/-!
# Rewriting the right-hand sides of single-assignment items

For a module whose combinational items each assign a whole variable once, in
dependency order (`chkSWTopo`), the environment of a cycle is the unique
solution of the items' equations (`VB.Proof.Solve`). So changing right-hand
sides keeps the cycle's environment as long as each new right-hand side
evaluates, in the old solution, to the old one (`ItemRel`); no ordering
argument about when a wire is read is needed.
-/

namespace VB

/-- The item `x = e` assigning a whole variable, as the checks see it. -/
theorem simple_assign_iff (nv : Nat) (width : VarId → Nat) (x w : Nat) (e : Expr w) :
    (CombItem.assign (.var x 0 w) e).simple nv width = true ↔
      x < nv ∧ width x = w ∧ x ∉ e.reads := by
  simp [CombItem.simple, and_assoc]

theorem simple_spec (nv : Nat) (width : VarId → Nat) (it : CombItem)
    (h : it.simple nv width = true) :
    ∃ (x w : Nat) (e : Expr w), it = .assign (.var x 0 w) e ∧ x < nv ∧ width x = w ∧ x ∉ e.reads := by
  cases it with
  | assign lv e =>
      cases lv with
      | var x lo v =>
          rename_i w
          simp only [CombItem.simple, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
            decide_eq_true_eq, List.contains_eq_any_beq, List.any_eq_false] at h
          obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
          subst h1 h3
          refine ⟨x, v, e, rfl, h2, h4, fun hx => ?_⟩
          have := h5 x hx
          simp at this
      | dyn x v off => simp [CombItem.simple] at h
      | mem m a lo v => simp [CombItem.simple] at h
  | proc ws b => simp [CombItem.simple] at h
  | instOut k j lv => simp [CombItem.simple] at h

/-- Pointwise relation between two lists. -/
inductive Rel2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Rel2 R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} : R a b → Rel2 R as bs → Rel2 R (a :: as) (b :: bs)

theorem Rel2.get {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : Rel2 R l l') :
    l.length = l'.length ∧ ∀ i (h1 : i < l.length) (h2 : i < l'.length), R l[i] l'[i] := by
  induction h with
  | nil => exact ⟨rfl, fun i h1 => absurd h1 (by simp)⟩
  | cons hr _ ih =>
      refine ⟨by simp [ih.1], fun i h1 h2 => ?_⟩
      cases i with
      | zero => exact hr
      | succ i => exact ih.2 i (by simpa using h1) (by simpa using h2)

/-- Every item's equation holds in `ρ`. -/
def EqHold (c : List CombItem) (ρ : Env) (μ : Mems) : Prop :=
  ∀ it ∈ c, ∀ (x w : Nat) (e : Expr w), it = .assign (.var x 0 w) e →
    ρ.getD x default = ⟨w, e.eval ρ μ⟩

/-- The new item is the old one with a right-hand side that evaluates alike in `ρ`. -/
def ItemRel (ρ : Env) (μ : Mems) (it it' : CombItem) : Prop :=
  ∃ (x w : Nat) (e e' : Expr w), it = .assign (.var x 0 w) e ∧ it' = .assign (.var x 0 w) e' ∧
    e'.eval ρ μ = e.eval ρ μ

theorem Val.insert_full' (old : Val) {w : Nat} (x : BitVec w) (h : old.w = w) :
    old.insert 0 x = ⟨w, x⟩ := by
  obtain ⟨ow, ob⟩ := old
  simp only at h
  subst h
  simp [Val.insert]

/-- The equation of one item, in the form `Sol` states it. -/
theorem assign_eq_iff (m : Module) (μ : Mems) (kout : Nat → Array Val → Array Val)
    (ρ0 ρ : Env) (h0 : m.envOK ρ0) (hρ : m.envOK ρ)
    (x w : Nat) (hx : x < m.vars.size) (hw : (m.vars[x]!).width = w) (e : Expr w) (hxe : x ∉ e.reads) :
    (m.combStep μ kout (rstEnv [x] ρ0 ρ) (.assign (.var x 0 w) e)).getD x default =
      ⟨w, e.eval ρ μ⟩ := by
  have hxρ : x < ρ.size := by rw [hρ.1]; exact hx
  have hxρ0 : x < ρ0.size := by rw [h0.1]; exact hx
  have hW : ∀ y ∈ [x], y < ρ.size := by intro y hy; simp at hy; subst hy; exact hxρ
  have hr : ∀ y, (rstEnv [x] ρ0 ρ).getD y default = if y = x then ρ0.getD x default else ρ.getD y default := by
    intro y
    rw [rstEnv_getD [x] ρ0 ρ hW y]
    by_cases hy : y = x
    · subst hy; simp
    · simp [hy]
  have hev : e.eval (rstEnv [x] ρ0 ρ) μ = e.eval ρ μ := by
    apply Expr.eval_congr
    intro y hy
    rw [hr y, if_neg (fun h => hxe (by subst h; exact hy))]
  have hw0 : (ρ0.getD x default).w = w := by
    rw [Array.getD_of_lt' _ _ _ hxρ0]
    exact (h0.2 x hxρ0).trans hw
  simp only [Module.combStep, LVal.loc, Loc.writeEnv]
  rw [modify_getD _ _ _ _ (Val.insert_default _ _), if_pos rfl, hr x, if_pos rfl, hev]
  rw [BitVec.setWidth_eq]
  exact Val.insert_full' _ _ hw0

/-- A solution satisfies the equations of its (simple) items. -/
theorem eqHold_of_sol (m : Module) (μ : Mems) (kout : Nat → Array Val → Array Val)
    (c : Array CombItem) (ρ0 ρ : Env) (h0 : m.envOK ρ0)
    (hs : Sol m kd0 kout μ c ρ0 ρ)
    (hsim : ∀ it ∈ c, it.simple m.vars.size (fun x => (m.vars[x]!).width) = true) :
    EqHold c.toList ρ μ := by
  intro it hit x w e hie
  subst hie
  obtain ⟨i, hi, hci⟩ := List.getElem_of_mem hit
  have hi' : i < c.size := by simpa using hi
  have hci' : c[i] = .assign (.var x 0 w) e := by simpa using hci
  have hq := (simple_assign_iff _ _ x w e).1 (hsim _ (by simpa using hit))
  have h3 := hs.2.2 i hi' x (by rw [hci']; simp [CombItem.writes, LVal.target])
  rw [h3]
  have : (c[i]).writes = [x] := by rw [hci']; rfl
  rw [this, hci']
  exact assign_eq_iff m μ kout ρ0 ρ h0 hs.1 x w hq.1 hq.2.1 e hq.2.2


theorem writes_assign (x w : Nat) (e : Expr w) :
    (CombItem.assign (.var x 0 w) e).writes = [x] := rfl

/-- A solution of the old items, with every new item evaluating alike in it, solves the new items. -/
theorem sol_of_rel (m m' : Module) (hv : m'.vars = m.vars)
    (μ : Mems) (kout : Nat → Array Val → Array Val) (ρ0 ρ : Env) (h0 : m.envOK ρ0)
    (hs : Sol m kd0 kout μ m.comb ρ0 ρ)
    (hsim : ∀ it ∈ m.comb, it.simple m.vars.size (fun x => (m.vars[x]!).width) = true)
    (hsim' : ∀ it ∈ m'.comb, it.simple m.vars.size (fun x => (m.vars[x]!).width) = true)
    (hsz : m.comb.size = m'.comb.size)
    (hrel : ∀ i (h1 : i < m.comb.size) (h2 : i < m'.comb.size),
      ItemRel ρ μ m.comb[i] m'.comb[i]) :
    Sol m' kd0 kout μ m'.comb ρ0 ρ := by
  have hE := eqHold_of_sol m μ kout m.comb ρ0 ρ h0 hs hsim
  have h0' : m'.envOK ρ0 := by unfold Module.envOK; rw [hv]; exact h0
  have hρ' : m'.envOK ρ := by unfold Module.envOK; rw [hv]; exact hs.1
  refine ⟨hρ', fun y hn => ?_, fun i hi x hx => ?_⟩
  · apply hs.2.1 y
    intro i hi
    obtain ⟨x, w, e, e', h1, h2, _⟩ := hrel i hi (by omega)
    have := hn i (by omega)
    rw [h2, writes_assign] at this
    rw [h1, writes_assign]
    exact this
  · obtain ⟨x', w, e, e', h1, h2, h3⟩ := hrel i (by omega) hi
    rw [h2, writes_assign] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    have hq := (simple_assign_iff _ _ x w e').1 (hsim' _ (Array.getElem_mem hi) |> fun h => by rwa [h2] at h)
    have hqe : ρ.getD x default = ⟨w, e.eval ρ μ⟩ :=
      hE _ (by simpa [h1] using Array.getElem_mem (xs := m.comb) (by omega : i < m.comb.size)) x w e h1
    rw [h2, writes_assign]
    rw [assign_eq_iff m' μ kout ρ0 ρ h0' hρ' x w (by rw [hv]; exact hq.1)
      (by rw [hv]; exact hq.2.1) e' hq.2.2, h3, hqe]

theorem solOK_of_simple (m : Module) (hsw : m.chkSWTopo kd0 = true)
    (hsim : ∀ it ∈ m.comb, it.simple m.vars.size (fun x => (m.vars[x]!).width) = true) :
    SolOK m kd0 kout0 m.comb := by
  obtain ⟨h1, h2⟩ := m.chkSWTopo_sound kd0 hsw
  refine ⟨h1, h2, fun it hit => ?_, fun it hit y hy => ?_, KoutRespects.kd0⟩
  · obtain ⟨x, w, e, h, _⟩ := simple_spec _ _ it (hsim it hit)
    subst h; trivial
  · obtain ⟨x, w, e, h, hx, _⟩ := simple_spec _ _ it (hsim it hit)
    subst h
    simp only [writes_assign, List.mem_singleton] at hy
    subst hy; exact hx

/-- Rewriting right-hand sides that evaluate alike in the solution keeps the cycle's environment. -/
theorem evalComb_rel (m : Module) (c' : Array CombItem)
    (hsw : m.chkSWTopo kd0 = true) (hsw' : ({ m with comb := c' } : Module).chkSWTopo kd0 = true)
    (hsim : ∀ it ∈ m.comb, it.simple m.vars.size (fun x => (m.vars[x]!).width) = true)
    (hsim' : ∀ it ∈ c', it.simple m.vars.size (fun x => (m.vars[x]!).width) = true)
    (hsz : m.comb.size = c'.size)
    (hrel : ∀ μ ρ, EqHold m.comb.toList ρ μ → ∀ i (h1 : i < m.comb.size) (h2 : i < c'.size),
      ItemRel ρ μ m.comb[i] c'[i])
    (μ : Mems) (ρ0 : Env) (h0 : m.envOK ρ0) :
    ({ m with comb := c' } : Module).evalComb μ kout0 ρ0 = m.evalComb μ kout0 ρ0 := by
  let m' : Module := { m with comb := c' }
  have hok := solOK_of_simple m hsw hsim
  have hok' : SolOK m' kd0 kout0 m'.comb := solOK_of_simple m' hsw' hsim'
  have s1 : Sol m kd0 kout0 μ m.comb ρ0 (m.comb.foldl (m.combStep μ kout0) ρ0) := sol_eval m kd0 kout0 μ m.comb hok ρ0 h0
  have s2 : Sol m' kd0 kout0 μ m'.comb ρ0 (m'.comb.foldl (m'.combStep μ kout0) ρ0) :=
    sol_eval m' kd0 kout0 μ m'.comb hok' ρ0 (by unfold Module.envOK; exact h0)
  have s1' : Sol m' kd0 kout0 μ m'.comb ρ0 (m.comb.foldl (m.combStep μ kout0) ρ0) :=
    sol_of_rel m m' rfl μ kout0 ρ0 _ h0 s1 hsim hsim' hsz
      (hrel μ _ (eqHold_of_sol m μ kout0 m.comb ρ0 _ h0 s1 hsim))
  have := sol_unique m' kd0 kout0 μ m'.comb hok' ρ0 _ _ (by unfold Module.envOK; exact h0) s1' s2
  exact this.symm

theorem DefsHold.insert {σ : Defs} {ρ : Env} {μ : Mems} (h : DefsHold σ ρ μ) (x : VarId) (a : AnyExpr)
    (ha : ρ.getD x default = ⟨a.w, a.e.eval ρ μ⟩) : DefsHold (σ.insert x a) ρ μ := by
  intro y b hb
  rw [Std.HashMap.getElem?_insert] at hb
  split at hb
  · rename_i hxy
    have : x = y := by simpa using hxy
    subst this
    cases hb
    exact ha
  · exact h y b hb

theorem DefsHold.empty (ρ : Env) (μ : Mems) : DefsHold ({} : Defs) ρ μ := by
  intro x a h
  simp at h

/-- The earlier assignments in the table hold in `ρ`. -/
def CsHold (cs : CseTab) (ρ : Env) (μ : Mems) : Prop :=
  ∀ (k : UInt64) (l : List (VarId × AnyExpr)), cs[k]? = some l →
    ∀ p, p ∈ l → ρ.getD p.1 default = ⟨p.2.w, p.2.e.eval ρ μ⟩

theorem CsHold.empty (ρ : Env) (μ : Mems) : CsHold ({} : CseTab) ρ μ := by
  intro k l h
  simp at h

theorem CsHold.insert {cs : CseTab} {ρ : Env} {μ : Mems} (h : CsHold cs ρ μ) (k : UInt64)
    (x : VarId) (a : AnyExpr) (ha : ρ.getD x default = ⟨a.w, a.e.eval ρ μ⟩) :
    CsHold (cs.insert k ((x, a) :: cs.getD k [])) ρ μ := by
  intro k' l hl p hp
  rw [Std.HashMap.getElem?_insert] at hl
  split at hl
  · rename_i hkk
    have hk : k = k' := by simpa using hkk
    subst hk
    cases hl
    rcases List.mem_cons.mp hp with hp | hp
    · subst hp; exact ha
    · cases hk : cs[k]? with
      | none => simp [Std.HashMap.getD_eq_getD_getElem?, hk] at hp
      | some l' =>
          exact h k l' hk p (by simpa [Std.HashMap.getD_eq_getD_getElem?, hk] using hp)
  · exact h k' l hl p hp

/-- A term found in the table evaluates like the variable that was assigned it. -/
theorem cseFind_eval {cs : CseTab} {ρ : Env} {μ : Mems} (h : CsHold cs ρ μ) {w : Nat} (e : Expr w)
    (y : VarId) (hy : cseFind cs e = some y) : (Expr.var y w).eval ρ μ = e.eval ρ μ := by
  unfold cseFind at hy
  split at hy
  · simp at hy
  · rename_i l hl
    obtain ⟨p, hp, hpy⟩ := Option.map_eq_some_iff.mp hy
    have hpm := List.mem_of_find?_eq_some hp
    have hpe := List.find?_some hp
    obtain ⟨hw, hh⟩ := eqA_sound _ _ hpe
    have hv := h _ l hl p hpm
    subst hpy
    obtain ⟨px, pw, pe⟩ := p
    simp only at hw hh hv
    subst hw
    cases eq_of_heq hh
    simp only [Expr.eval]
    rw [getD_zero_get, hv]
    simp [Val.get]

theorem cseOr_eval {cs : CseTab} {ρ : Env} {μ : Mems} (h : CsHold cs ρ μ) {w : Nat} (e : Expr w) :
    (cseOr cs e).eval ρ μ = e.eval ρ μ := by
  unfold cseOr
  cases hc : cseFind cs e with
  | none => rfl
  | some y => exact cseFind_eval h e y hc

/-- Rewriting the items, recording definitions that hold: each new item evaluates alike. -/
theorem rwItemsWith_rel (cfg : PPARewrite.Config) (nv : Nat) (width : VarId → Nat) (inl : VarId → AnyExpr → Bool)
    (cseOk : VarId → Bool) (ρ : Env) (μ : Mems) :
    ∀ (c : List CombItem) (σ : Defs) (cs : CseTab), DefsHold σ ρ μ → CsHold cs ρ μ → EqHold c ρ μ →
      (∀ it ∈ c, it.simple nv width = true) →
      Rel2 (ItemRel ρ μ) c (rwItemsWith cfg inl cseOk σ cs c) := by
  intro c
  induction c with
  | nil => intros; exact Rel2.nil
  | cons it rest ih =>
      intro σ cs hσ hcs hE hsim
      obtain ⟨x, w, e, h1, -⟩ := simple_spec nv width it (hsim it List.mem_cons_self)
      subst h1
      have hev : (rwEWith cfg σ e).eval ρ μ = e.eval ρ μ := eval_rwEWith cfg σ ρ μ hσ e
      have hx : ρ.getD x default = ⟨w, e.eval ρ μ⟩ := hE _ List.mem_cons_self x w e rfl
      have hev2 : (if cseOk x then cseOr cs (rwEWith cfg σ e) else rwEWith cfg σ e).eval ρ μ = e.eval ρ μ := by
        split
        · rw [cseOr_eval hcs, hev]
        · exact hev
      simp only [rwItemsWith]
      generalize he' : (if cseOk x = true then cseOr cs (rwEWith cfg σ e) else rwEWith cfg σ e) = e' at hev2 ⊢
      refine Rel2.cons ⟨x, w, e, e', rfl, rfl, hev2⟩ (ih _ _ ?_ ?_ ?_ ?_)
      · by_cases hr : inl x ⟨w, e'⟩ = true
        · simp only [hr, if_true]; exact hσ.insert x ⟨w, e'⟩ (by rw [hx, hev2])
        · simp only [hr, if_false]; exact hσ
      · by_cases hr : inl x ⟨w, e'⟩ = true
        · simp only [hr, Bool.or_true, if_true]; exact hcs
        · simp only [hr, Bool.or_false]
          split
          · exact hcs
          · exact hcs.insert _ x ⟨w, e'⟩ (by rw [hx, hev2])
      · exact fun it hit => hE it (List.mem_cons_of_mem _ hit)
      · exact fun it hit => hsim it (List.mem_cons_of_mem _ hit)

abbrev rwItems_rel := rwItemsWith_rel {}

end VB
