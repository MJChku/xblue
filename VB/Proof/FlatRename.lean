-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import VB.Proof.EvalReads
import VB.Flatten

/-!
# P7a `FlatRename`: renaming lemmas for flattening

Flattening renames a child's variables and memories by injective maps
(`fun x => x + vo`, `fun m => m + mo`). The child's semantics is recovered
from the flat environment through a correspondence (`VCorr`, `MCorr`): the
flat environment, read through the renaming, agrees with the child's own.

* `Expr.eval_rename` — a renamed expression evaluates in the flat
  environment as the original does in the child's;
* `Stmt.exec_rename` — a renamed statement keeps the correspondence of the
  block-local environment, the pending environment and the pending memories
  (for variables and memories the statement mentions).
-/

namespace VB

/-- Memories an expression refers to. -/
def Expr.mems : {w : Nat} → Expr w → List MemId
  | _, .const _ => []
  | _, .var _ _ => []
  | _, .mem m _ a => m :: a.mems
  | _, .un _ e => e.mems
  | _, .bin _ a b => a.mems ++ b.mems
  | _, .cmp _ a b => a.mems ++ b.mems
  | _, .red _ e => e.mems
  | _, .shift _ e n => e.mems ++ n.mems
  | _, .mux c t e => c.mems ++ t.mems ++ e.mems
  | _, .concat a b => a.mems ++ b.mems
  | _, .repl _ e => e.mems
  | _, .zext _ e => e.mems
  | _, .sext _ e => e.mems
  | _, .extract _ _ e => e.mems
  | _, .dynExtract _ e o => e.mems ++ o.mems

def LVal.mems : LVal → List MemId
  | .var _ _ _ => []
  | .dyn _ _ o => o.mems
  | .mem m a _ _ => m :: a.mems

/-- Memories an assignment target writes. -/
def LVal.memTarget : LVal → List MemId
  | .mem m _ _ _ => [m]
  | _ => []

def Stmt.mems : Stmt → List MemId
  | .skip => []
  | .seq a b => a.mems ++ b.mems
  | .ite c t e => c.mems ++ t.mems ++ e.mems
  | .assign _ lv e => lv.mems ++ e.mems

def Stmt.memWrites : Stmt → List MemId
  | .skip => []
  | .seq a b => a.memWrites ++ b.memWrites
  | .ite _ t e => t.memWrites ++ e.memWrites
  | .assign _ lv _ => lv.memTarget

/-- The flat environment `ρ`, read through the renaming `fv`, agrees with
    `ρ'` on `S`. -/
def VCorr (fv : VarId → VarId) (ρ ρ' : Env) (S : List VarId) : Prop :=
  ∀ x ∈ S, ρ.getD (fv x) default = ρ'.getD x default

/-- Likewise for memories. -/
def MCorr (fm : MemId → MemId) (μ μ' : Mems) (T : List MemId) : Prop :=
  ∀ m ∈ T, μ.getD (fm m) #[] = μ'.getD m #[]

theorem VCorr.mono {fv : VarId → VarId} {ρ ρ' : Env} {S S' : List VarId}
    (h : VCorr fv ρ ρ' S) (hs : ∀ x ∈ S', x ∈ S) : VCorr fv ρ ρ' S' :=
  fun x hx => h x (hs x hx)

theorem MCorr.mono {fm : MemId → MemId} {μ μ' : Mems} {T T' : List MemId}
    (h : MCorr fm μ μ' T) (hs : ∀ m ∈ T', m ∈ T) : MCorr fm μ μ' T' :=
  fun x hx => h x (hs x hx)

theorem Expr.eval_rename {w : Nat} (fv : VarId → VarId) (fm : MemId → MemId) (e : Expr w)
    (ρ ρ' : Env) (μ μ' : Mems) (hv : VCorr fv ρ ρ' e.reads) (hm : MCorr fm μ μ' e.mems) :
    (e.rename fv fm).eval ρ μ = e.eval ρ' μ' := by
  induction e with
  | const v => rfl
  | var x w =>
      simp only [Expr.rename, Expr.eval]
      rw [getD_zero_get, getD_zero_get, hv x (by simp [Expr.reads])]
  | mem m w a iha =>
      simp only [Expr.rename, Expr.eval]
      rw [iha (hv.mono (by simp [Expr.reads])) (hm.mono (by simp [Expr.mems]; grind))]
      rw [hm m (by simp [Expr.mems])]
  | un op e ih =>
      simp only [Expr.rename, Expr.eval]
      rw [ih (hv.mono (by simp [Expr.reads])) (hm.mono (by simp [Expr.mems]))]
  | bin op a b iha ihb =>
      simp only [Expr.rename, Expr.eval]
      rw [iha (hv.mono (by simp [Expr.reads]; grind)) (hm.mono (by simp [Expr.mems]; grind)),
        ihb (hv.mono (by simp [Expr.reads]; grind)) (hm.mono (by simp [Expr.mems]; grind))]
  | cmp op a b iha ihb =>
      simp only [Expr.rename, Expr.eval]
      rw [iha (hv.mono (by simp [Expr.reads]; grind)) (hm.mono (by simp [Expr.mems]; grind)),
        ihb (hv.mono (by simp [Expr.reads]; grind)) (hm.mono (by simp [Expr.mems]; grind))]
  | red op e ih =>
      simp only [Expr.rename, Expr.eval]
      rw [ih (hv.mono (by simp [Expr.reads])) (hm.mono (by simp [Expr.mems]))]
  | shift op e n ihe ihn =>
      simp only [Expr.rename, Expr.eval]
      rw [ihe (hv.mono (by simp [Expr.reads]; grind)) (hm.mono (by simp [Expr.mems]; grind)),
        ihn (hv.mono (by simp [Expr.reads]; grind)) (hm.mono (by simp [Expr.mems]; grind))]
  | mux c t e ihc iht ihe =>
      simp only [Expr.rename, Expr.eval]
      rw [ihc (hv.mono (by simp [Expr.reads]; grind)) (hm.mono (by simp [Expr.mems]; grind)),
        iht (hv.mono (by simp [Expr.reads]; grind)) (hm.mono (by simp [Expr.mems]; grind)),
        ihe (hv.mono (by simp [Expr.reads]; grind)) (hm.mono (by simp [Expr.mems]; grind))]
  | concat a b iha ihb =>
      simp only [Expr.rename, Expr.eval]
      rw [iha (hv.mono (by simp [Expr.reads]; grind)) (hm.mono (by simp [Expr.mems]; grind)),
        ihb (hv.mono (by simp [Expr.reads]; grind)) (hm.mono (by simp [Expr.mems]; grind))]
  | repl n e ih =>
      simp only [Expr.rename, Expr.eval]
      rw [ih (hv.mono (by simp [Expr.reads])) (hm.mono (by simp [Expr.mems]))]
  | zext v e ih =>
      simp only [Expr.rename, Expr.eval]
      rw [ih (hv.mono (by simp [Expr.reads])) (hm.mono (by simp [Expr.mems]))]
  | sext v e ih =>
      simp only [Expr.rename, Expr.eval]
      rw [ih (hv.mono (by simp [Expr.reads])) (hm.mono (by simp [Expr.mems]))]
  | extract lo v e ih =>
      simp only [Expr.rename, Expr.eval]
      rw [ih (hv.mono (by simp [Expr.reads])) (hm.mono (by simp [Expr.mems]))]
  | dynExtract v e o ihe iho =>
      simp only [Expr.rename, Expr.eval]
      rw [ihe (hv.mono (by simp [Expr.reads]; grind)) (hm.mono (by simp [Expr.mems]; grind)),
        iho (hv.mono (by simp [Expr.reads]; grind)) (hm.mono (by simp [Expr.mems]; grind))]

/-! ### Locations and writes -/

def Loc.map (fv : VarId → VarId) (fm : MemId → MemId) : Loc → Loc
  | .var i lo v => .var (fv i) lo v
  | .mem m a lo v => .mem (fm m) a lo v

theorem LVal.loc_rename (fv : VarId → VarId) (fm : MemId → MemId) (lv : LVal)
    (ρ ρ' : Env) (μ μ' : Mems) (hv : VCorr fv ρ ρ' lv.reads) (hm : MCorr fm μ μ' lv.mems) :
    (lv.rename fv fm).loc ρ μ = (lv.loc ρ' μ').map fv fm := by
  cases lv with
  | var i lo v => rfl
  | dyn i v o =>
      simp only [LVal.rename, LVal.loc, Loc.map]
      rw [Expr.eval_rename fv fm o ρ ρ' μ μ' hv hm]
  | mem m a lo v =>
      simp only [LVal.rename, LVal.loc, Loc.map]
      rw [Expr.eval_rename fv fm a ρ ρ' μ μ' hv (hm.mono (by simp [LVal.mems]; grind))]

theorem modify_getD_mems (μ : Mems) (j k : Nat) (g : Array Val → Array Val) (hg : g #[] = #[]) :
    (μ.modify j g).getD k #[] = if j = k then g (μ.getD j #[]) else μ.getD k #[] := by
  by_cases hj : j < μ.size
  · exact Array.getD_modify' _ _ _ _ _ hj
  · rw [Array.modify_of_ge _ _ _ hj, Array.getD_of_ge _ _ _ hj, hg]
    split
    · rename_i h; subst h; rw [Array.getD_of_ge _ _ _ hj]
    · rfl

theorem Loc.writeEnv_corr (fv : VarId → VarId) (fm : MemId → MemId)
    (hinj : ∀ a b, fv a = fv b → a = b) {w : Nat} (x : BitVec w) (l : Loc) (ρ ρ' : Env)
    (S : List VarId) (h : VCorr fv ρ ρ' S) :
    VCorr fv ((l.map fv fm).writeEnv x ρ) (l.writeEnv x ρ') S := by
  cases l with
  | var i lo v =>
      intro y hy
      simp only [Loc.map, Loc.writeEnv]
      rw [modify_getD _ _ _ _ (Val.insert_default _ _), modify_getD _ _ _ _ (Val.insert_default _ _)]
      by_cases hiy : i = y
      · subst hiy; simp only [if_true]; rw [h i hy]
      · rw [if_neg hiy, if_neg (fun hh => hiy (hinj _ _ hh))]; exact h y hy
  | mem m a lo v => exact h

theorem Loc.write_corr (fv : VarId → VarId) (fm : MemId → MemId)
    (hinjv : ∀ a b, fv a = fv b → a = b) (hinjm : ∀ a b, fm a = fm b → a = b)
    {w : Nat} (x : BitVec w) (l : Loc) (p p' : Env × Mems) (S : List VarId) (T : List MemId)
    (hv : VCorr fv p.1 p'.1 S) (hm : MCorr fm p.2 p'.2 T) :
    VCorr fv ((l.map fv fm).write x p).1 (l.write x p').1 S ∧
      MCorr fm ((l.map fv fm).write x p).2 (l.write x p').2 T := by
  obtain ⟨ρ, μ⟩ := p
  obtain ⟨ρ', μ'⟩ := p'
  simp only at hv hm
  cases l with
  | var i lo v =>
      refine ⟨?_, hm⟩
      have := Loc.writeEnv_corr fv fm hinjv x (.var i lo v) ρ ρ' S hv
      exact this
  | mem m a lo v =>
      refine ⟨hv, ?_⟩
      intro n hn
      simp only [Loc.map, Loc.write]
      let g : Array Val → Array Val := fun r => r.modify a (·.insert lo (x.setWidth v))
      have hg : g #[] = #[] := by simp [g, Array.modify_of_ge]
      rw [modify_getD_mems μ (fm m) (fm n) g hg, modify_getD_mems μ' m n g hg]
      by_cases hmn : m = n
      · subst hmn; simp only [if_true]; rw [hm m hn]
      · rw [if_neg hmn, if_neg (fun hh => hmn (hinjm _ _ hh))]; exact hm n hn

/-! ### Statements -/

theorem Stmt.exec_rename (fv : VarId → VarId) (fm : MemId → MemId)
    (hinjv : ∀ a b, fv a = fv b → a = b) (hinjm : ∀ a b, fm a = fm b → a = b)
    (μ μ' : Mems) (s : Stmt) (cur cur' : Env) (pend pend' : Env × Mems)
    (S : List VarId) (T : List MemId)
    (hS : ∀ x ∈ s.reads ++ s.writes, x ∈ S) (hT : ∀ m ∈ s.mems, m ∈ T)
    (hμ : MCorr fm μ μ' T) :
    VCorr fv cur cur' S → VCorr fv pend.1 pend'.1 S → MCorr fm pend.2 pend'.2 T →
    VCorr fv ((s.rename fv fm).exec μ cur pend).1 (s.exec μ' cur' pend').1 S ∧
    VCorr fv ((s.rename fv fm).exec μ cur pend).2.1 (s.exec μ' cur' pend').2.1 S ∧
    MCorr fm ((s.rename fv fm).exec μ cur pend).2.2 (s.exec μ' cur' pend').2.2 T := by
  induction s generalizing cur cur' pend pend' with
  | skip => intro h1 h2 h3; exact ⟨h1, h2, h3⟩
  | seq a b iha ihb =>
      intro h1 h2 h3
      simp only [Stmt.rename, Stmt.exec]
      obtain ⟨g1, g2, g3⟩ := iha cur cur' pend pend'
        (fun x hx => hS x (by simp only [Stmt.reads, Stmt.writes, List.mem_append] at hx ⊢; grind))
        (fun m hm => hT m (by simp [Stmt.mems, hm])) h1 h2 h3
      exact ihb _ _ _ _
        (fun x hx => hS x (by simp only [Stmt.reads, Stmt.writes, List.mem_append] at hx ⊢; grind))
        (fun m hm => hT m (by simp [Stmt.mems, hm])) g1 g2 g3
  | ite c t e iht ihe =>
      intro h1 h2 h3
      have hc : (c.rename fv fm).eval cur μ = c.eval cur' μ' :=
        Expr.eval_rename fv fm c cur cur' μ μ'
          (h1.mono (fun x hx => hS x (by simp [Stmt.reads, hx])))
          (hμ.mono (fun m hm => hT m (by simp [Stmt.mems, hm])))
      simp only [Stmt.rename, Stmt.exec]
      rw [hc]
      split
      · exact iht cur cur' pend pend'
          (fun x hx => hS x (by simp only [Stmt.reads, Stmt.writes, List.mem_append] at hx ⊢; grind))
          (fun m hm => hT m (by simp [Stmt.mems, hm])) h1 h2 h3
      · exact ihe cur cur' pend pend'
          (fun x hx => hS x (by simp only [Stmt.reads, Stmt.writes, List.mem_append] at hx ⊢; grind))
          (fun m hm => hT m (by simp [Stmt.mems, hm])) h1 h2 h3
  | assign nb lv e =>
      intro h1 h2 h3
      have hl : (lv.rename fv fm).loc cur μ = (lv.loc cur' μ').map fv fm :=
        LVal.loc_rename fv fm lv cur cur' μ μ'
          (h1.mono (fun x hx => hS x (by simp [Stmt.reads, hx])))
          (hμ.mono (fun m hm => hT m (by simp [Stmt.mems, hm])))
      have he : (e.rename fv fm).eval cur μ = e.eval cur' μ' :=
        Expr.eval_rename fv fm e cur cur' μ μ'
          (h1.mono (fun x hx => hS x (by simp [Stmt.reads, hx])))
          (hμ.mono (fun m hm => hT m (by simp [Stmt.mems, hm])))
      cases nb with
      | false =>
          simp only [Stmt.rename, Stmt.exec]
          rw [hl, he]
          exact ⟨Loc.writeEnv_corr fv fm hinjv _ _ _ _ _ h1, h2, h3⟩
      | true =>
          simp only [Stmt.rename, Stmt.exec]
          rw [hl, he]
          obtain ⟨g1, g2⟩ := Loc.write_corr fv fm hinjv hinjm _ _ pend pend' S T h2 h3
          exact ⟨h1, g1, g2⟩

/-! ### Combinational items (instance-free modules) -/

/-- Variables an item mentions (reads, including the body of a procedural
    block unfiltered, and writes). -/
def CombItem.vars : CombItem → List VarId
  | .assign lv e => lv.reads ++ lv.target.toList ++ e.reads
  | .proc ws body => ws ++ body.reads ++ body.writes
  | .instOut _ _ lv => lv.reads ++ lv.target.toList

def CombItem.memRefs : CombItem → List MemId
  | .assign lv e => lv.mems ++ e.mems
  | .proc _ body => body.mems
  | .instOut _ _ lv => lv.mems

theorem VCorr.empty (fv : VarId → VarId) (S : List VarId) : VCorr fv (#[] : Env) #[] S := by
  intro x _
  simp [Array.getD_eq_getD_getElem?]

theorem reset_corr (fv : VarId → VarId) (hinj : ∀ a b, fv a = fv b → a = b) (ws : List VarId)
    (ρ ρ' : Env) (S : List VarId) (h : VCorr fv ρ ρ' S) :
    VCorr fv ((ws.map fv).foldl (fun ρ x => ρ.modify x fun v => Val.zero v.w) ρ)
      (ws.foldl (fun ρ x => ρ.modify x fun v => Val.zero v.w) ρ') S := by
  intro y hy
  rw [reset_getD, reset_getD]
  have hiff : fv y ∈ ws.map fv ↔ y ∈ ws := by
    constructor
    · intro hm
      obtain ⟨z, hz, hzy⟩ := List.mem_map.mp hm
      exact hinj _ _ hzy ▸ hz
    · exact fun hm => List.mem_map.mpr ⟨y, hm, rfl⟩
  by_cases hyw : y ∈ ws
  · rw [if_pos (hiff.mpr hyw), if_pos hyw, h y hy]
  · rw [if_neg (fun hh => hyw (hiff.mp hh)), if_neg hyw]; exact h y hy

theorem CombItem.step_rename (fv : VarId → VarId) (fm : MemId → MemId)
    (hinjv : ∀ a b, fv a = fv b → a = b) (hinjm : ∀ a b, fm a = fm b → a = b)
    (M m' : Module)
    (μ μ' : Mems) (it : CombItem) (ρ ρ' : Env) (S : List VarId) (T : List MemId)
    (hS : ∀ x ∈ it.vars, x ∈ S) (hT : ∀ m ∈ it.memRefs, m ∈ T)
    (hμ : MCorr fm μ μ' T) (hc : VCorr fv ρ ρ' S) :
    VCorr fv (M.combStep μ (fun _ _ => #[]) ρ (it.rename fv fm))
      (m'.combStep μ' (fun _ _ => #[]) ρ' it) S := by
  cases it with
  | assign lv e =>
      simp only [Module.combStep, CombItem.rename]
      have hl := LVal.loc_rename fv fm lv ρ ρ' μ μ'
        (hc.mono (fun x hx => hS x (by simp [CombItem.vars, hx])))
        (hμ.mono (fun m hm => hT m (by simp [CombItem.memRefs, hm])))
      have he := Expr.eval_rename fv fm e ρ ρ' μ μ'
        (hc.mono (fun x hx => hS x (by simp [CombItem.vars, hx])))
        (hμ.mono (fun m hm => hT m (by simp [CombItem.memRefs, hm])))
      rw [hl, he]
      exact Loc.writeEnv_corr fv fm hinjv _ _ _ _ _ hc
  | proc ws body =>
      simp only [Module.combStep, CombItem.rename]
      have h0 := reset_corr fv hinjv ws ρ ρ' S hc
      exact (Stmt.exec_rename fv fm hinjv hinjm μ μ' body _ _ (#[], μ) (#[], μ') S T
        (fun x hx => hS x (by simp only [CombItem.vars, List.mem_append]; simp only [List.mem_append] at hx; grind))
        (fun m hm => hT m (by simpa [CombItem.memRefs] using hm)) hμ h0 (VCorr.empty fv S) hμ).1
  | instOut k j lv =>
      simp only [Module.combStep, CombItem.rename]
      have hl := LVal.loc_rename fv fm lv ρ ρ' μ μ'
        (hc.mono (fun x hx => hS x (by simp [CombItem.vars, hx])))
        (hμ.mono (fun m hm => hT m (by simp [CombItem.memRefs, hm])))
      have hw : (lv.rename fv fm).width = lv.width := by cases lv <;> rfl
      rw [hl, hw]
      exact Loc.writeEnv_corr fv fm hinjv _ _ _ _ _ hc

end VB
