-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import VB.Proof.OptSolve

/-!
# Dead-wire elimination keeps the machine

`Module.optDce m dead` drops the assignments to variables `dead` calls dead,
when (checked) no kept item, clocked block or output reads or writes one, and
no register is dead. The two environments then agree on every live variable
(`evalComb_dce_agree`), which is all the machine reads.
-/

namespace VB

/-- The environments agree on the variables `dead` calls live. -/
def LiveAgree (dead : VarId → Bool) (ρ ρ' : Env) : Prop :=
  ∀ y, dead y = false → ρ.getD y default = ρ'.getD y default

/-- An assignment, which, if kept, touches no dead variable. -/
def DceOK (dead : VarId → Bool) (it : CombItem) : Prop :=
  (∃ (lv : LVal) (w : Nat) (e : Expr w), it = .assign lv e) ∧
  (it.deadTgt dead = false → ∀ v ∈ it.rd ++ it.writes, dead v = false)

theorem dce_fold (m m' : Module) (μ : Mems) (dead : VarId → Bool) :
    ∀ (c : List CombItem), (∀ it ∈ c, DceOK dead it) → ∀ (ρ ρ' : Env), LiveAgree dead ρ ρ' →
      LiveAgree dead (c.foldl (m.combStep μ kout0) ρ) ((dceItems dead c).foldl (m'.combStep μ kout0) ρ') := by
  intro c
  induction c with
  | nil => intro _ ρ ρ' h; exact h
  | cons it rest ih =>
      intro hc ρ ρ' h
      obtain ⟨⟨lv, w, e, hit⟩, hk⟩ := hc it List.mem_cons_self
      have hrest : ∀ it' ∈ rest, DceOK dead it' := fun it' h' => hc it' (List.mem_cons_of_mem _ h')
      subst hit
      by_cases hd : (CombItem.assign lv e).deadTgt dead = true
      · -- dropped: the old run only changes a dead variable
        have hd' : dceItems dead (CombItem.assign lv e :: rest) = dceItems dead rest := by
          simp [dceItems, hd]
        rw [hd', List.foldl_cons]
        apply ih hrest
        intro y hy
        refine Eq.trans ?_ (h y hy)
        cases lv with
        | var x lo v =>
            simp only [Module.combStep, LVal.loc]
            apply Loc.writeEnv_frame
            simp only [CombItem.deadTgt] at hd
            simp only [Loc.tgt, Option.toList_some, List.mem_singleton]
            intro hxy; subst hxy; rw [hd] at hy; exact absurd hy (by simp)
        | dyn x v o => simp [CombItem.deadTgt] at hd
        | mem mm a lo v => simp [CombItem.deadTgt] at hd
      · have hd0 : (CombItem.assign lv e).deadTgt dead = false := by simpa using hd
        have hall := hk hd0
        have hd' : dceItems dead (CombItem.assign lv e :: rest) =
            CombItem.assign lv e :: dceItems dead rest := by
          simp [dceItems, hd0]
        rw [hd', List.foldl_cons, List.foldl_cons]
        apply ih hrest
        have hr1 : ∀ v ∈ lv.reads, ρ.getD v default = ρ'.getD v default :=
          fun v hv => h v (hall v (by simp [CombItem.rd, hv]))
        have hr2 : ∀ v ∈ e.reads, ρ.getD v default = ρ'.getD v default :=
          fun v hv => h v (hall v (by simp [CombItem.rd, hv]))
        intro y hy
        simp only [Module.combStep]
        rw [LVal.loc_congr lv ρ ρ' μ hr1, Expr.eval_congr e ρ ρ' μ hr2]
        exact Loc.writeEnv_congr _ _ _ _ _ (h y hy)

theorem Stmt.exec_agree (μ : Mems) (dead : VarId → Bool) :
    ∀ (s : Stmt) (cur cur' : Env) (pend pend' : Env × Mems),
      (∀ x ∈ s.reads ++ s.writes, dead x = false) → LiveAgree dead cur cur' →
      LiveAgree dead pend.1 pend'.1 → pend.2 = pend'.2 →
      LiveAgree dead (s.exec μ cur pend).1 (s.exec μ cur' pend').1 ∧
      LiveAgree dead (s.exec μ cur pend).2.1 (s.exec μ cur' pend').2.1 ∧
      (s.exec μ cur pend).2.2 = (s.exec μ cur' pend').2.2 := by
  intro s
  induction s with
  | skip => intro cur cur' pend pend' _ h1 h2 h3; exact ⟨h1, h2, h3⟩
  | seq a b iha ihb =>
      intro cur cur' pend pend' hS h1 h2 h3
      simp only [Stmt.reads, Stmt.writes, List.mem_append] at hS
      simp only [Stmt.exec]
      obtain ⟨g1, g2, g3⟩ := iha cur cur' pend pend' (fun x hx => hS x (by simp only [List.mem_append] at hx ⊢; grind)) h1 h2 h3
      exact ihb _ _ _ _ (fun x hx => hS x (by simp only [List.mem_append] at hx ⊢; grind)) g1 g2 g3
  | ite c t e iht ihe =>
      intro cur cur' pend pend' hS h1 h2 h3
      simp only [Stmt.reads, Stmt.writes, List.mem_append] at hS
      have hc : c.eval cur μ = c.eval cur' μ :=
        Expr.eval_congr c cur cur' μ (fun x hx => h1 x (hS x (by simp [hx])))
      simp only [Stmt.exec]
      rw [hc]
      split
      · exact iht cur cur' pend pend' (fun x hx => hS x (by simp only [List.mem_append] at hx ⊢; grind)) h1 h2 h3
      · exact ihe cur cur' pend pend' (fun x hx => hS x (by simp only [List.mem_append] at hx ⊢; grind)) h1 h2 h3
  | assign nb lv e =>
      intro cur cur' pend pend' hS h1 h2 h3
      simp only [Stmt.reads, Stmt.writes, List.mem_append] at hS
      have hl : lv.loc cur μ = lv.loc cur' μ :=
        LVal.loc_congr lv cur cur' μ (fun x hx => h1 x (hS x (by simp [hx])))
      have he : e.eval cur μ = e.eval cur' μ :=
        Expr.eval_congr e cur cur' μ (fun x hx => h1 x (hS x (by simp [hx])))
      cases nb with
      | false =>
          simp only [Stmt.exec]
          rw [hl, he]
          exact ⟨fun y hy => Loc.writeEnv_congr _ _ _ _ _ (h1 y hy), h2, h3⟩
      | true =>
          simp only [Stmt.exec]
          rw [hl, he]
          refine ⟨h1, fun y hy => ?_, ?_⟩
          · cases lv.loc cur' μ with
            | var i lo v => simp only [Loc.write]; exact Loc.writeEnv_congr _ (Loc.var i lo v) _ _ _ (h2 y hy)
            | mem mm a lo v => simp only [Loc.write]; exact h2 y hy
          · cases lv.loc cur' μ with
            | var i lo v => simp only [Loc.write]; exact h3
            | mem mm a lo v => simp only [Loc.write]; rw [h3]


theorem seqNext_agree (m : Module) (dead : VarId → Bool)
    (hseq : ∀ b ∈ m.seq, ∀ v ∈ b.body.reads ++ b.body.writes, dead v = false)
    (μ : Mems) (ρ ρ' : Env) (h : LiveAgree dead ρ ρ') :
    LiveAgree dead (m.seqNext ρ μ).1 (m.seqNext ρ' μ).1 ∧ (m.seqNext ρ μ).2 = (m.seqNext ρ' μ).2 := by
  unfold Module.seqNext
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  have key : ∀ (l : List SeqBlock), (∀ b ∈ l, ∀ v ∈ b.body.reads ++ b.body.writes, dead v = false) →
      ∀ (p p' : Env × Mems), LiveAgree dead p.1 p'.1 → p.2 = p'.2 →
      LiveAgree dead (l.foldl (fun pend b => (b.body.exec μ ρ pend).2) p).1
        (l.foldl (fun pend b => (b.body.exec μ ρ' pend).2) p').1 ∧
      (l.foldl (fun pend b => (b.body.exec μ ρ pend).2) p).2 =
        (l.foldl (fun pend b => (b.body.exec μ ρ' pend).2) p').2 := by
    intro l
    induction l with
    | nil => intro _ p p' h1 h2; exact ⟨h1, h2⟩
    | cons b rest ih =>
        intro hl p p' h1 h2
        simp only [List.foldl_cons]
        obtain ⟨g1, g2, g3⟩ := Stmt.exec_agree μ dead b.body ρ ρ' p p'
          (hl b List.mem_cons_self) h h1 h2
        exact ih (fun b' hb' => hl b' (List.mem_cons_of_mem _ hb')) _ _ g2 g3
  exact key m.seq.toList (fun b hb => hseq b (by simpa using hb)) (ρ, μ) (ρ', μ) h rfl

end VB
