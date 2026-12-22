-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import VB.Proof.OptSolve
import VB.Proof.OptDce

/-!
# The passes keep the machine

* `Module.optSubst m inl`: constant folding and the replacement of wires by
  recorded definitions (`rwItems`). `optSubst_equiv`.
* `Module.optDce m dead`: dead-wire elimination. `optDce_equiv`.
* `Module.renameWires`: `renameWires_equiv` (names are not observable).

Each pass first checks, at run time, what its proof needs of its input and
output (`chkSWTopo` and the shape of the items, and for dead wires that nothing
live reads them) and returns the input module unchanged when a check fails.
So the theorems hold for every module and every choice of `inl` and `dead`.
-/

namespace VB

theorem equiv_of_evalComb' (m : Module) (c' : Array CombItem)
    (h : ∀ μ ρ0, m.envOK ρ0 → ({ m with comb := c' } : Module).evalComb μ kout0 ρ0 = m.evalComb μ kout0 ρ0) :
    Mealy.Equiv ({ m with comb := c' } : Module).flatDen m.flatDen := by
  have hc : ∀ s i, ({ m with comb := c' } : Module).cycleEnv kout0 s i = m.cycleEnv kout0 s i :=
    fun s i => h s.mems _ (m.start_envOK s i)
  refine Mealy.Equiv.of_map (M := ({ m with comb := c' } : Module).flatDen) (N := m.flatDen) id ?_ ?_
    (fun _ h => h) (fun t ht => ⟨t, ht, rfl⟩)
  · intro s i
    simp only [Module.flatDen, id]
    have := hc s i
    simp only [Module.cycleEnv] at this
    simp only [Module.readOuts, Module.cycleEnv]
    rw [this]
  · intro s i
    simp only [Module.flatDen, id]
    have := hc s i
    simp only [Module.cycleEnv] at this
    simp only [Module.nextF, Module.seqNext, Module.restrict, Module.cycleEnv]
    rw [this]

/-- Constant folding and wire replacement. -/
def Module.optSubst (m : Module) (inl : VarId → AnyExpr → Bool) (cseOk : VarId → Bool)
    (cfg : PPARewrite.Config := {}) : Module :=
  let nv := m.vars.size
  let wd := fun x => (m.vars[x]!).width
  let c' := (rwItemsWith cfg inl cseOk {} {} m.comb.toList).toArray
  if m.chkSWTopo kd0 && m.comb.all (·.simple nv wd) &&
      ({ m with comb := c' } : Module).chkSWTopo kd0 && c'.all (·.simple nv wd)
  then { m with comb := c' } else m

theorem rwItemsWith_length (cfg : PPARewrite.Config) (inl : VarId → AnyExpr → Bool) (cseOk : VarId → Bool) :
    ∀ (c : List CombItem) (σ : Defs) (cs : CseTab), (rwItemsWith cfg inl cseOk σ cs c).length = c.length := by
  intro c
  induction c with
  | nil => intro σ cs; rfl
  | cons it rest ih =>
      intro σ cs
      cases it with
      | assign lv e =>
          cases lv with
          | var x lo v => simp only [rwItemsWith, List.length_cons, ih]
          | dyn x v o => simp only [rwItemsWith, List.length_cons, ih]
          | mem m a lo v => simp only [rwItemsWith, List.length_cons, ih]
      | proc ws b => simp only [rwItemsWith, List.length_cons, ih]
      | instOut k j lv => simp only [rwItemsWith, List.length_cons, ih]

abbrev rwItems_length := rwItemsWith_length {}

theorem optSubst_equiv (m : Module) (inl : VarId → AnyExpr → Bool) (cseOk : VarId → Bool)
    (cfg : PPARewrite.Config := {}) :
    Mealy.Equiv (m.optSubst inl cseOk cfg).flatDen m.flatDen := by
  unfold Module.optSubst
  dsimp only
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Array.all_eq_true_iff_forall_mem] at hc
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
    apply equiv_of_evalComb'
    intro μ ρ0 h0
    refine evalComb_rel m _ h1 h3 h2 h4 ?_ ?_ μ ρ0 h0
    · simp [rwItemsWith_length]
    · intro μ ρ hE i hi1 hi2
      have := (rwItemsWith_rel cfg m.vars.size (fun x => (m.vars[x]!).width) inl cseOk ρ μ
        m.comb.toList {} {} (DefsHold.empty ρ μ) (CsHold.empty ρ μ) hE (fun it hit => h2 it (by simpa using hit))).get
      have h := this.2 i (by simpa using hi1) (by simpa using hi2)
      rw [Array.getElem_toList] at h
      simpa using h
  · exact Mealy.Equiv.refl _

/-! ## Dead wires -/

theorem readOuts_agree (m : Module) (dead : VarId → Bool) (h3 : ∀ x ∈ m.outputs, (!dead x) = true)
    (ρ ρ' : Env) (h : LiveAgree dead ρ ρ') : m.readOuts ρ = m.readOuts ρ' := by
  simp only [Module.readOuts]
  apply Array.ext (by simp)
  intro j hj1 hj2
  simp only [Array.getElem_map]
  have hj : j < m.outputs.size := by simpa using hj1
  exact h _ (by simpa using h3 _ (Array.getElem_mem hj))

theorem nextF_agree (m : Module) (dead : VarId → Bool)
    (hseq : ∀ b ∈ m.seq, ∀ v ∈ b.body.reads ++ b.body.writes, dead v = false)
    (hs : ∀ x : Nat, x < m.vars.size → (m.vars.getD x default).isState = true → dead x = false)
    (s : FState) (ρ ρ' : Env) (h : LiveAgree dead ρ ρ') : m.nextF ρ s = m.nextF ρ' s := by
  obtain ⟨g1, g2⟩ := seqNext_agree m dead hseq s.mems ρ ρ' h
  simp only [Module.nextF]
  congr 1
  · apply Array.ext (by simp [Module.restrict])
    intro i h1 h2
    have hi : i < m.vars.size := by simpa [Module.restrict] using h1
    simp only [Module.restrict, Array.getElem_mapIdx]
    split
    · rename_i hst
      rw [getD_zero_get, getD_zero_get, g1 i (hs i hi (by rwa [Array.getD_of_lt' _ _ _ hi]))]
    · rfl

def CombItem.isAssign : CombItem → Bool
  | .assign .. => true
  | _ => false

/-- Dead-wire elimination, when nothing live reads a dead wire. -/
def Module.optDce (m : Module) (dead : VarId → Bool) : Module :=
  if m.comb.all (fun it => it.isAssign && (it.deadTgt dead || (it.rd ++ it.writes).all (fun v => !dead v))) &&
      m.seq.all (fun b => (b.body.reads ++ b.body.writes).all (fun v => !dead v)) &&
      m.outputs.all (fun x => !dead x) &&
      (List.range m.vars.size).all (fun i => !((m.vars[i]!).isState) || !dead i)
  then { m with comb := (dceItems dead m.comb.toList).toArray } else m

theorem optDce_equiv (m : Module) (dead : VarId → Bool) :
    Mealy.Equiv (m.optDce dead).flatDen m.flatDen := by
  unfold Module.optDce
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Array.all_eq_true_iff_forall_mem, List.all_eq_true,
      List.mem_range] at hc
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
    have hok : ∀ it ∈ m.comb.toList, DceOK dead it := by
      intro it hit
      have := h1 it (by simpa using hit)
      simp only [Bool.or_eq_true, List.all_eq_true, Bool.not_eq_true'] at this
      refine ⟨?_, fun hd v hv => ?_⟩
      · cases it with
        | assign lv e => exact ⟨lv, _, e, rfl⟩
        | proc ws b => simp [CombItem.isAssign] at this
        | instOut k j lv => simp [CombItem.isAssign] at this
      · rcases this.2 with h | h
        · rw [h] at hd; exact absurd hd (by simp)
        · exact h v hv
    have hseq : ∀ b ∈ m.seq, ∀ v ∈ b.body.reads ++ b.body.writes, dead v = false := by
      intro b hb v hv
      have := h2 b hb
      simpa using this v hv
    -- the environments agree on live variables
    have hag : ∀ (s : FState) (i : Array Val),
        LiveAgree dead (m.cycleEnv kout0 s i)
          (({ m with comb := (dceItems dead m.comb.toList).toArray } : Module).cycleEnv kout0 s i) := by
      intro s i
      unfold Module.cycleEnv Module.evalComb
      rw [← Array.foldl_toList, ← Array.foldl_toList]
      exact dce_fold m _ s.mems dead _ hok _ _ (fun _ _ => rfl)
    have hs : ∀ x : Nat, x < m.vars.size → (m.vars.getD x default).isState = true → dead x = false := by
      intro x hx hst
      have := h4 x hx
      rw [Module.vars_getElem!_eq, hst] at this
      simpa using this
    refine Mealy.Equiv.of_map (M := ({ m with comb := (dceItems dead m.comb.toList).toArray } : Module).flatDen)
      (N := m.flatDen) id ?_ ?_ (fun _ h => h) (fun t ht => ⟨t, ht, rfl⟩)
    · intro (s : FState) i
      show m.readOuts _ = m.readOuts _
      exact readOuts_agree m dead h3 _ _ (fun y hy => ((hag s i) y hy).symm)
    · intro (s : FState) i
      show m.nextF _ s = m.nextF _ s
      exact nextF_agree m dead hseq hs s _ _ (fun y hy => ((hag s i) y hy).symm)
  · exact Mealy.Equiv.refl _

/-! ## Names -/

theorem renameWires_equiv (m : Module) (f : VarId → Option String) :
    Mealy.Equiv (m.renameWires f).flatDen m.flatDen := by
  have hv : ∀ i, ((m.renameWires f).vars.getD i default).width = (m.vars.getD i default).width ∧
      ((m.renameWires f).vars.getD i default).isState = (m.vars.getD i default).isState ∧
      ((m.renameWires f).vars.getD i default).init = (m.vars.getD i default).init := by
    intro i
    by_cases hi : i < m.vars.size
    · have hi' : i < (m.renameWires f).vars.size := by simpa [Module.renameWires] using hi
      rw [Array.getD_of_lt' _ _ _ hi', Array.getD_of_lt' _ _ _ hi]
      simp [Module.renameWires]
    · have hi' : ¬ i < (m.renameWires f).vars.size := by simpa [Module.renameWires] using hi
      rw [Array.getD_of_ge _ _ _ hi', Array.getD_of_ge _ _ _ hi]
      simp
  have hsz : (m.renameWires f).vars.size = m.vars.size := by simp [Module.renameWires]
  have hb : ∀ s, (m.renameWires f).startBase s = m.startBase s := by
    intro s
    unfold Module.startBase
    apply Array.ext (by simp [Module.renameWires])
    intro k h1 h2
    simp [Module.renameWires]
  have hst : ∀ s i, (m.renameWires f).start s i = m.start s i := by
    intro s i
    unfold Module.start
    rw [hb]
    have : (m.renameWires f).startStep i = m.startStep i := by
      funext ρ j
      unfold Module.startStep
      dsimp only
      rw [(hv _).1]
      rfl
    rw [this]
    rfl
  have hce : ∀ s i, (m.renameWires f).cycleEnv kout0 s i = m.cycleEnv kout0 s i := by
    intro s i
    unfold Module.cycleEnv
    rw [hst]
    rfl
  have hrs : ∀ ρ, (m.renameWires f).restrict ρ = m.restrict ρ := by
    intro ρ
    unfold Module.restrict
    apply Array.ext (by simp [Module.renameWires])
    intro k h1 h2
    simp [Module.renameWires]
  have hok : ∀ s, (m.renameWires f).okState s = m.okState s := by
    intro s
    unfold Module.okState
    simp only [hsz, (hv _).1, (hv _).2.1, (hv _).2.2]
    rfl
  refine Mealy.Equiv.of_map (M := (m.renameWires f).flatDen) (N := m.flatDen) id ?_ ?_
    (fun s h => ?_) (fun t ht => ⟨t, ?_, rfl⟩)
  · intro (s : FState) i
    show m.readOuts _ = m.readOuts _
    rw [hce]
    rfl
  · intro (s : FState) i
    show (m.renameWires f).nextF _ s = m.nextF _ s
    simp only [Module.nextF, Module.seqNext, hrs, hce]
    rfl
  · show m.okState s = true
    rw [← hok]; exact h
  · show (m.renameWires f).okState t = true
    rw [hok]; exact ht

end VB
