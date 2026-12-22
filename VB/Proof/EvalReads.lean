-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import VB.Theory
import VB.Proof.SchedTopo
import VB.Proof.WellShaped

/-!
# P4 `EvalReads`: evaluation depends only on what is read
-/

namespace VB

theorem Val.get_default (w : Nat) : (default : Val).get w = 0#w := by
  simp [Val.get, default, Inhabited.default]
  intro h; subst h; rfl

theorem getD_zero_get (ρ : Env) (x w : Nat) :
    (ρ.getD x (Val.zero w)).get w = (ρ.getD x default).get w := by
  by_cases h : x < ρ.size
  · rw [Array.getD_of_lt' _ _ _ h, Array.getD_of_lt' _ _ _ h]
  · rw [Array.getD_of_ge _ _ _ h, Array.getD_of_ge _ _ _ h, Val.get_default]
    simp [Val.get, Val.zero]

theorem Val.eq_default (v : Val) (h : v.w = 0) : v = default := by
  obtain ⟨w, bv⟩ := v
  simp only at h
  subst h
  exact congrArg (Val.mk 0) (BitVec.eq_nil bv)

theorem Val.insert_default {v : Nat} (lo : Nat) (x : BitVec v) :
    (default : Val).insert lo x = default := by
  apply Val.eq_default
  rw [Val.insert_w]; rfl

theorem Array.modify_of_ge {α : Type} (a : Array α) (i : Nat) (f : α → α) (h : ¬ i < a.size) :
    a.modify i f = a := by
  simp [Array.modify, Array.modifyM, h]

theorem modify_getD (ρ : Env) (i y : Nat) (f : Val → Val) (hf : f default = default) :
    (ρ.modify i f).getD y default = if i = y then f (ρ.getD i default) else ρ.getD y default := by
  by_cases hi : i < ρ.size
  · exact Array.getD_modify' _ _ _ _ _ hi
  · rw [Array.modify_of_ge _ _ _ hi, Array.getD_of_ge _ _ _ hi, hf]
    split
    · rename_i h; subst h; rw [Array.getD_of_ge _ _ _ hi]
    · rfl

def Env.agree (S : List VarId) (ρ ρ' : Env) : Prop :=
  ∀ x ∈ S, ρ.getD x default = ρ'.getD x default

theorem Expr.eval_congr {w : Nat} (e : Expr w) (ρ ρ' : Env) (μ : Mems) :
    (∀ x ∈ e.reads, ρ.getD x default = ρ'.getD x default) → e.eval ρ μ = e.eval ρ' μ := by
  induction e with
  | const v => intro _; rfl
  | var x w =>
      intro h
      simp only [Expr.eval]
      rw [getD_zero_get, getD_zero_get, h x (by simp [Expr.reads])]
  | mem m w a iha =>
      intro h
      simp only [Expr.eval]
      rw [iha (fun x hx => h x (by simpa [Expr.reads] using hx))]
  | un op e ih =>
      intro h; simp only [Expr.eval]
      rw [ih (fun x hx => h x (by simpa [Expr.reads] using hx))]
  | bin op a b iha ihb =>
      intro h; simp only [Expr.eval]
      rw [iha (fun x hx => h x (by simp [Expr.reads, hx])),
        ihb (fun x hx => h x (by simp [Expr.reads, hx]))]
  | cmp op a b iha ihb =>
      intro h; simp only [Expr.eval]
      rw [iha (fun x hx => h x (by simp [Expr.reads, hx])),
        ihb (fun x hx => h x (by simp [Expr.reads, hx]))]
  | red op e ih =>
      intro h; simp only [Expr.eval]
      rw [ih (fun x hx => h x (by simpa [Expr.reads] using hx))]
  | shift op e n ihe ihn =>
      intro h; simp only [Expr.eval]
      rw [ihe (fun x hx => h x (by simp [Expr.reads, hx])),
        ihn (fun x hx => h x (by simp [Expr.reads, hx]))]
  | mux c t e ihc iht ihe =>
      intro h; simp only [Expr.eval]
      rw [ihc (fun x hx => h x (by simp [Expr.reads, hx])),
        iht (fun x hx => h x (by simp [Expr.reads, hx])),
        ihe (fun x hx => h x (by simp [Expr.reads, hx]))]
  | concat a b iha ihb =>
      intro h; simp only [Expr.eval]
      rw [iha (fun x hx => h x (by simp [Expr.reads, hx])),
        ihb (fun x hx => h x (by simp [Expr.reads, hx]))]
  | repl n e ih =>
      intro h; simp only [Expr.eval]
      rw [ih (fun x hx => h x (by simpa [Expr.reads] using hx))]
  | zext v e ih =>
      intro h; simp only [Expr.eval]
      rw [ih (fun x hx => h x (by simpa [Expr.reads] using hx))]
  | sext v e ih =>
      intro h; simp only [Expr.eval]
      rw [ih (fun x hx => h x (by simpa [Expr.reads] using hx))]
  | extract lo v e ih =>
      intro h; simp only [Expr.eval]
      rw [ih (fun x hx => h x (by simpa [Expr.reads] using hx))]
  | dynExtract v e o ihe iho =>
      intro h; simp only [Expr.eval]
      rw [ihe (fun x hx => h x (by simp [Expr.reads, hx])),
        iho (fun x hx => h x (by simp [Expr.reads, hx]))]

/-! ### Writes to environments -/

def Loc.tgt : Loc → Option VarId
  | .var i _ _ => some i
  | .mem .. => none

theorem LVal.loc_tgt (lv : LVal) (ρ : Env) (μ : Mems) : (lv.loc ρ μ).tgt = lv.target := by
  cases lv <;> rfl

theorem LVal.loc_congr (lv : LVal) (ρ ρ' : Env) (μ : Mems)
    (h : ∀ x ∈ lv.reads, ρ.getD x default = ρ'.getD x default) : lv.loc ρ μ = lv.loc ρ' μ := by
  cases lv with
  | var i lo v => rfl
  | dyn i v o => simp only [LVal.loc]; rw [Expr.eval_congr o ρ ρ' μ h]
  | mem m a lo v => simp only [LVal.loc]; rw [Expr.eval_congr a ρ ρ' μ h]

theorem Loc.writeEnv_frame {w : Nat} (x : BitVec w) (l : Loc) (ρ : Env) (y : VarId)
    (h : y ∉ l.tgt.toList) : (l.writeEnv x ρ).getD y default = ρ.getD y default := by
  cases l with
  | var i lo v =>
      simp only [Loc.writeEnv]
      rw [modify_getD _ _ _ _ (Val.insert_default _ _)]
      have : i ≠ y := fun hh => h (by simp [Loc.tgt, hh])
      rw [if_neg this]
  | mem _ _ _ _ => rfl

theorem Loc.writeEnv_congr {w : Nat} (x : BitVec w) (l : Loc) (ρ ρ' : Env) (y : VarId)
    (h : ρ.getD y default = ρ'.getD y default) :
    (l.writeEnv x ρ).getD y default = (l.writeEnv x ρ').getD y default := by
  cases l with
  | var i lo v =>
      simp only [Loc.writeEnv]
      rw [modify_getD _ _ _ _ (Val.insert_default _ _), modify_getD _ _ _ _ (Val.insert_default _ _)]
      by_cases hi : i = y
      · subst hi; simp only [if_true]; rw [h]
      · rw [if_neg hi, if_neg hi, h]
  | mem _ _ _ _ => exact h

/-! ### Statements -/

theorem Stmt.exec_frame (μ : Mems) (s : Stmt) (cur : Env) (pend : Env × Mems) (y : VarId) :
    y ∉ s.writes → (s.exec μ cur pend).1.getD y default = cur.getD y default := by
  induction s generalizing cur pend with
  | skip => intro _; rfl
  | seq a b iha ihb =>
      intro h
      simp only [Stmt.writes, List.mem_append, not_or] at h
      simp only [Stmt.exec]
      rw [ihb _ _ h.2, iha _ _ h.1]
  | ite c t e iht ihe =>
      intro h
      simp only [Stmt.writes, List.mem_append, not_or] at h
      simp only [Stmt.exec]
      split
      · exact iht _ _ h.1
      · exact ihe _ _ h.2
  | assign nb lv e =>
      intro h
      cases nb with
      | false =>
          simp only [Stmt.exec]
          apply Loc.writeEnv_frame
          rw [LVal.loc_tgt]
          simpa [Stmt.writes] using h
      | true => rfl

theorem Stmt.exec_congr (μ : Mems) (s : Stmt) (cur cur' : Env) (pend pend' : Env × Mems)
    (S : List VarId) (hS : ∀ x ∈ s.reads ++ s.writes, x ∈ S) :
    Env.agree S cur cur' → Env.agree S (s.exec μ cur pend).1 (s.exec μ cur' pend').1 := by
  induction s generalizing cur cur' pend pend' with
  | skip => exact id
  | seq a b iha ihb =>
      intro h
      simp only [Stmt.exec]
      apply ihb
      · intro x hx; apply hS; simp only [Stmt.reads, Stmt.writes, List.mem_append] at hx ⊢; grind
      · refine iha _ _ _ _ ?_ h
        intro x hx; apply hS; simp only [Stmt.reads, Stmt.writes, List.mem_append] at hx ⊢; grind
  | ite c t e iht ihe =>
      intro h
      have hc : c.eval cur μ = c.eval cur' μ :=
        Expr.eval_congr c cur cur' μ (fun x hx => h x (hS x (by simp [Stmt.reads, hx])))
      simp only [Stmt.exec]
      rw [hc]
      split
      · refine iht _ _ _ _ ?_ h
        intro x hx; apply hS; simp only [Stmt.reads, Stmt.writes, List.mem_append] at hx ⊢; grind
      · refine ihe _ _ _ _ ?_ h
        intro x hx; apply hS; simp only [Stmt.reads, Stmt.writes, List.mem_append] at hx ⊢; grind
  | assign nb lv e =>
      intro h
      have hl : lv.loc cur μ = lv.loc cur' μ :=
        LVal.loc_congr lv cur cur' μ (fun x hx => h x (hS x (by simp [Stmt.reads, hx])))
      have he : e.eval cur μ = e.eval cur' μ :=
        Expr.eval_congr e cur cur' μ (fun x hx => h x (hS x (by simp [Stmt.reads, hx])))
      cases nb with
      | false =>
          simp only [Stmt.exec]
          rw [hl, he]
          intro y hy
          exact Loc.writeEnv_congr _ _ _ _ _ (h y hy)
      | true => exact h

/-! ### Combinational items -/

/-- Instance output functions respect the dependency summaries: output `j`
    of instance `k` depends only on the inputs `kd k j`. -/
def KoutRespects (kd : Nat → Nat → Array Nat) (kout : Nat → Array Val → Array Val) : Prop :=
  ∀ k j (a b : Array Val), (∀ i ∈ kd k j, a.getD i default = b.getD i default) →
    (kout k a).getD j default = (kout k b).getD j default

/-- A procedural block writes only the variables it declares as its own. -/
def CombItem.WF : CombItem → Prop
  | .proc ws body => ∀ x ∈ body.writes, x ∈ ws
  | _ => True

theorem reset_getD (ws : List Nat) :
    ∀ (ρ : Env) (y : Nat),
      (ws.foldl (fun ρ x => ρ.modify x fun v => Val.zero v.w) ρ).getD y default =
        if y ∈ ws then Val.zero (ρ.getD y default).w else ρ.getD y default := by
  induction ws with
  | nil => intro ρ y; simp
  | cons x ws ih =>
      intro ρ y
      rw [List.foldl_cons, ih, modify_getD _ _ _ _ rfl]
      by_cases hxy : x = y
      · subst hxy
        rw [if_pos rfl, if_pos List.mem_cons_self]
        by_cases hy : x ∈ ws
        · rw [if_pos hy]; rfl
        · rw [if_neg hy]
      · rw [if_neg hxy]
        by_cases hy : y ∈ ws
        · rw [if_pos hy, if_pos (List.mem_cons_of_mem _ hy)]
        · have hn : y ∉ x :: ws := by
            intro hh
            rcases List.mem_cons.mp hh with h1 | h1
            · exact hxy h1.symm
            · exact hy h1
          rw [if_neg hy, if_neg hn]

theorem Module.combStep_frame (m : Module) (μ : Mems) (kout : Nat → Array Val → Array Val)
    (it : CombItem) (ρ : Env) (x : VarId) (hwf : it.WF) :
    x ∉ it.writes → (m.combStep μ kout ρ it).getD x default = ρ.getD x default := by
  intro h
  cases it with
  | assign lv e =>
      simp only [Module.combStep]
      apply Loc.writeEnv_frame
      rw [LVal.loc_tgt]; simpa [CombItem.writes] using h
  | proc ws body =>
      simp only [Module.combStep]
      have hb : x ∉ body.writes := fun hh => h (hwf x hh)
      have hw : x ∉ ws := by simpa [CombItem.writes] using h
      rw [Stmt.exec_frame _ _ _ _ _ hb, reset_getD, if_neg hw]
  | instOut k j lv =>
      simp only [Module.combStep]
      apply Loc.writeEnv_frame
      rw [LVal.loc_tgt]; simpa [CombItem.writes] using h

/-- The variables read by the actuals an instance output depends on. -/
def Module.instReads (m : Module) (kd : Nat → Nat → Array Nat) (k j : Nat) : List VarId :=
  (kd k j).toList.flatMap fun i => (((m.insts[k]?.map (·.ins)).getD #[])[i]?.map fun a => a.e.reads).getD []

theorem Module.readsWith_instOut (m : Module) (kd : Nat → Nat → Array Nat) (k j : Nat) (lv : LVal) :
    (CombItem.instOut k j lv).readsWith m kd = lv.reads ++ m.instReads kd k j := rfl

theorem Module.kidIns_congr (m : Module) (kd : Nat → Nat → Array Nat) (ρ ρ' : Env) (μ : Mems)
    (k j : Nat)
    (h : ∀ y ∈ m.instReads kd k j, ρ.getD y default = ρ'.getD y default) :
    ∀ i ∈ kd k j, (m.kidIns ρ μ k).getD i default = (m.kidIns ρ' μ k).getD i default := by
  intro i hi
  unfold Module.kidIns
  cases hk : m.insts[k]? with
  | none => rfl
  | some inst =>
      simp only
      by_cases hlt : i < inst.ins.size
      · rw [Array.getD_of_lt' _ _ _ (by simpa using hlt), Array.getD_of_lt' _ _ _ (by simpa using hlt)]
        simp only [Array.getElem_map]
        rw [Expr.eval_congr _ ρ ρ' μ]
        intro y hy
        apply h y
        simp only [Module.instReads, hk, List.mem_flatMap]
        refine ⟨i, by simpa using hi, ?_⟩
        simp [Array.getElem?_eq_getElem hlt, hy]
      · rw [Array.getD_of_ge _ _ _ (by simpa using hlt), Array.getD_of_ge _ _ _ (by simpa using hlt)]

/-- The refined form used for dependency summaries: the values read agree,
    the variables written have the same widths, and the one written
    variable `x` we look at has the same old value. -/
theorem Module.combStep_congr' (m : Module) (kd : Nat → Nat → Array Nat) (μ : Mems)
    (kout : Nat → Array Val → Array Val) (it : CombItem) (ρ ρ' : Env) (hwf : it.WF)
    (hk : KoutRespects kd kout)
    (hr : ∀ y ∈ it.readsWith m kd, ρ.getD y default = ρ'.getD y default)
    (hwid : ∀ y ∈ it.writes, (ρ.getD y default).w = (ρ'.getD y default).w)
    (x : VarId) (hx : x ∈ it.writes) (hx0 : ρ.getD x default = ρ'.getD x default) :
    (m.combStep μ kout ρ it).getD x default = (m.combStep μ kout ρ' it).getD x default := by
  cases it with
  | assign lv e =>
      simp only [Module.combStep]
      have hl : lv.loc ρ μ = lv.loc ρ' μ :=
        LVal.loc_congr lv ρ ρ' μ (fun y hy => hr y (by simp [CombItem.readsWith, hy]))
      have he : e.eval ρ μ = e.eval ρ' μ :=
        Expr.eval_congr e ρ ρ' μ (fun y hy => hr y (by simp [CombItem.readsWith, hy]))
      rw [hl, he]
      exact Loc.writeEnv_congr _ _ _ _ _ hx0
  | proc ws body =>
      simp only [Module.combStep]
      have hag : Env.agree (body.reads ++ ws)
          (ws.foldl (fun ρ x => ρ.modify x fun v => Val.zero v.w) ρ)
          (ws.foldl (fun ρ x => ρ.modify x fun v => Val.zero v.w) ρ') := by
        intro y hy
        rw [reset_getD, reset_getD]
        by_cases hyw : y ∈ ws
        · rw [if_pos hyw, if_pos hyw, hwid y (by simp [CombItem.writes, hyw])]
        · rw [if_neg hyw, if_neg hyw]
          apply hr y
          have : y ∈ body.reads := by simpa [hyw] using hy
          simp only [CombItem.readsWith, List.mem_append, List.mem_filter]
          simp [this, hyw]
      exact Stmt.exec_congr μ body _ _ _ _ (body.reads ++ ws)
        (fun y hy => by
          rcases List.mem_append.mp hy with h1 | h1
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (hwf y h1)) hag x (by simp [CombItem.writes] at hx; simp [hx])
  | instOut k j lv =>
      simp only [Module.combStep]
      have hl : lv.loc ρ μ = lv.loc ρ' μ :=
        LVal.loc_congr lv ρ ρ' μ (fun y hy => hr y (by simp [CombItem.readsWith, hy]))
      have hv : (kout k (m.kidIns ρ μ k)).getD j default = (kout k (m.kidIns ρ' μ k)).getD j default := by
        apply hk
        apply Module.kidIns_congr m kd ρ ρ' μ k j
        intro y hy
        apply hr y
        rw [Module.readsWith_instOut, List.mem_append]
        simp [hy]
      rw [hl, hv]
      exact Loc.writeEnv_congr _ _ _ _ _ hx0

theorem Module.combStep_congr (m : Module) (kd : Nat → Nat → Array Nat) (μ : Mems)
    (kout : Nat → Array Val → Array Val) (it : CombItem) (ρ ρ' : Env) (hwf : it.WF)
    (hk : KoutRespects kd kout)
    (h : ∀ x ∈ it.readsWith m kd ++ it.writes, ρ.getD x default = ρ'.getD x default) :
    ∀ x ∈ it.writes, (m.combStep μ kout ρ it).getD x default =
      (m.combStep μ kout ρ' it).getD x default := by
  intro x hx
  apply m.combStep_congr' kd μ kout it ρ ρ' hwf hk
    (fun y hy => h y (List.mem_append_left _ hy))
    (fun y hy => by rw [h y (List.mem_append_right _ hy)]) x hx
    (h x (List.mem_append_right _ hx))

end VB
