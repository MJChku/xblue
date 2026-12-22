-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import XBlue.Lower
import XBlue.Lower.Correct
import XBlue.Lower.FastEq
import VB.Proof.EvalReads
import VB.Proof.WellShaped
import VB.Proof.FlatState
import VB.Proof.FlatWF

/-!
# E1: subexpression sharing keeps the meaning

`hoist` (in `XBlue.Emit`) turns subexpressions reached more than once into
wires. Its pointer-identity bookkeeping is not provable, so this file
specifies what it builds as a relation, `HoistRel m m'`: `m'` is `m` with
extra wires `_s<k>`, each assigned a copy of an expression of the module
(its subterms replaced by earlier wires) before the first item that reads
it, and each reading of such an expression replaced by the wire. A wire
may be reused by later items only while none of the variables its
expression reads has been written (`CombRel`).

`hoistRel_equiv` proves every related pair equivalent. `hoistSpec` picks a
related module when there is one, and `hoistSpec_equiv` is the package's
statement. What stays trusted: that the `hoist` the emitter runs builds a
module related to its input (not checked by Lean; checked by co-simulation).
-/

namespace XBlue
namespace Emit

open VB

/-- A shared expression `c` (over variables below the module's size) and its wire. -/
structure Wire where
  x : Nat
  w : Nat
  c : VB.Expr w

/-- `e'` is `e` with some subterms equal to a wire's expression replaced by the wire. -/
inductive Rep (W : List Wire) : {w : Nat} → VB.Expr w → VB.Expr w → Prop
  | refl {w : Nat} (e : VB.Expr w) : Rep W e e
  | wire {w : Nat} (e : VB.Expr w) (wr : Wire) (hm : wr ∈ W) (hw : wr.w = w) (he : HEq wr.c e) :
      Rep W e (.var wr.x w)
  | mem {w a : Nat} (m : MemId) (e e' : VB.Expr a) : Rep W e e' → Rep W (.mem m w e) (.mem m w e')
  | un {w : Nat} (op : VB.UnOp) (e e' : VB.Expr w) : Rep W e e' → Rep W (.un op e) (.un op e')
  | bin {w : Nat} (op : VB.BinOp) (a a' b b' : VB.Expr w) :
      Rep W a a' → Rep W b b' → Rep W (.bin op a b) (.bin op a' b')
  | cmp {w : Nat} (op : VB.CmpOp) (a a' b b' : VB.Expr w) :
      Rep W a a' → Rep W b b' → Rep W (.cmp op a b) (.cmp op a' b')
  | red {w : Nat} (op : VB.RedOp) (e e' : VB.Expr w) : Rep W e e' → Rep W (.red op e) (.red op e')
  | shift {w a : Nat} (op : VB.ShOp) (e e' : VB.Expr w) (n n' : VB.Expr a) :
      Rep W e e' → Rep W n n' → Rep W (.shift op e n) (.shift op e' n')
  | mux {w : Nat} (c c' : VB.Expr 1) (t t' e e' : VB.Expr w) :
      Rep W c c' → Rep W t t' → Rep W e e' → Rep W (.mux c t e) (.mux c' t' e')
  | concat {w v : Nat} (a a' : VB.Expr w) (b b' : VB.Expr v) :
      Rep W a a' → Rep W b b' → Rep W (.concat a b) (.concat a' b')
  | repl {w : Nat} (n : Nat) (e e' : VB.Expr w) : Rep W e e' → Rep W (.repl n e) (.repl n e')
  | zext {w : Nat} (v : Nat) (e e' : VB.Expr w) : Rep W e e' → Rep W (.zext v e) (.zext v e')
  | sext {w : Nat} (v : Nat) (e e' : VB.Expr w) : Rep W e e' → Rep W (.sext v e) (.sext v e')
  | extract {w : Nat} (lo v : Nat) (e e' : VB.Expr w) :
      Rep W e e' → Rep W (.extract lo v e) (.extract lo v e')
  | dynExtract {w a : Nat} (v : Nat) (e e' : VB.Expr w) (o o' : VB.Expr a) :
      Rep W e e' → Rep W o o' → Rep W (.dynExtract v e o) (.dynExtract v e' o')

/-- The wires hold the values of their expressions. -/
def WiresHold (W : List Wire) (ρ : VB.Env) (μ : VB.Mems) : Prop :=
  ∀ wr ∈ W, ρ.getD wr.x default = ⟨wr.w, wr.c.eval ρ μ⟩

theorem Rep.eval {W : List Wire} {ρ : VB.Env} {μ : VB.Mems} (hW : ∀ wr ∈ W, ρ.getD wr.x default = ⟨wr.w, wr.c.eval ρ μ⟩)
    {w : Nat} {e e' : VB.Expr w} (h : Rep W e e') : e'.eval ρ μ = e.eval ρ μ := by
  induction h with
  | refl e => rfl
  | wire e wr hm hw he =>
    subst hw
    cases he
    simp only [VB.Expr.eval]
    rw [getD_zero_get, hW wr hm]
    simp [Val.get]
  | mem m e e' _ ih => simp only [VB.Expr.eval, ih]
  | un op e e' _ ih => simp only [VB.Expr.eval, ih]
  | bin op a a' b b' _ _ iha ihb => simp only [VB.Expr.eval, iha, ihb]
  | cmp op a a' b b' _ _ iha ihb => simp only [VB.Expr.eval, iha, ihb]
  | red op e e' _ ih => simp only [VB.Expr.eval, ih]
  | shift op e e' n n' _ _ ihe ihn => simp only [VB.Expr.eval, ihe, ihn]
  | mux c c' t t' e e' _ _ _ ihc iht ihe => simp only [VB.Expr.eval, ihc, iht, ihe]
  | concat a a' b b' _ _ iha ihb => simp only [VB.Expr.eval, iha, ihb]
  | repl n e e' _ ih => simp only [VB.Expr.eval, ih]
  | zext v e e' _ ih => simp only [VB.Expr.eval, ih]
  | sext v e e' _ ih => simp only [VB.Expr.eval, ih]
  | extract lo v e e' _ ih => simp only [VB.Expr.eval, ih]
  | dynExtract v e e' o o' _ _ ihe iho => simp only [VB.Expr.eval, ihe, iho]

/-- `lv'` is `lv` with its index expressions rewritten. -/
inductive LRep (W : List Wire) : LVal → LVal → Prop
  | var (x lo v : Nat) : LRep W (.var x lo v) (.var x lo v)
  | dyn (x v : Nat) {a : Nat} (o o' : VB.Expr a) : Rep W o o' → LRep W (.dyn x v o) (.dyn x v o')
  | mem (m : MemId) {a : Nat} (ad ad' : VB.Expr a) (lo v : Nat) :
      Rep W ad ad' → LRep W (.mem m ad lo v) (.mem m ad' lo v)

theorem LRep.target {W : List Wire} {lv lv' : LVal} (h : LRep W lv lv') : lv'.target = lv.target := by
  cases h <;> rfl

theorem LRep.loc {W : List Wire} {ρ : VB.Env} {μ : VB.Mems}
    (hW : ∀ wr ∈ W, ρ.getD wr.x default = ⟨wr.w, wr.c.eval ρ μ⟩) {lv lv' : LVal} (h : LRep W lv lv') :
    lv'.loc ρ μ = lv.loc ρ μ := by
  cases h with
  | var => rfl
  | dyn x v o o' h => simp only [LVal.loc, Rep.eval hW h]
  | mem m ad ad' lo v h => simp only [LVal.loc, Rep.eval hW h]

/-- A new wire: the wire and the definition emitted for it. -/
structure NW where
  wr : Wire
  c' : VB.Expr wr.w

/-- The new wires of an item get the next variables, their definitions rewrite
    their expressions with the wires before them, and read only old variables. -/
def NWOk (n : Nat) : List Nat → List Wire → List NW → Prop
  | _, _, [] => True
  | fi, W, nw :: nws => nw.wr.x = n + fi.length ∧ Rep W nw.wr.c nw.c' ∧
      (∀ y ∈ nw.wr.c.reads, y < n) ∧ NWOk n (fi ++ [nw.wr.w]) (W ++ [nw.wr]) nws

/-- The hoisted items `out` of the items `src`: `W` the wires available (all
    defined earlier, none of their variables rewritten since), `fi`/`fo` the
    widths of the wires made before/after. Only assignments are hoisted. -/
inductive CombRel (n : Nat) : List Wire → List Nat → List CombItem → List CombItem → List Nat → Prop
  | nil (W : List Wire) (fi : List Nat) : CombRel n W fi [] [] fi
  | assign (W : List Wire) (fi : List Nat) (lv lv' : LVal) {w : Nat} (e e' : VB.Expr w)
      (rest out' : List CombItem) (fo : List Nat) (nws : List NW) (W' : List Wire)
      (hnw : NWOk n fi W nws) (he : Rep (W ++ nws.map NW.wr) e e')
      (hlv : LRep (W ++ nws.map NW.wr) lv lv')
      (hW' : ∀ wr ∈ W', wr ∈ W ++ nws.map NW.wr ∧ ∀ t ∈ lv.target.toList, t ∉ wr.c.reads)
      (hrest : CombRel n W' (fi ++ nws.map (·.wr.w)) rest out' fo) :
      CombRel n W fi (.assign lv e :: rest)
        (nws.map (fun nw => CombItem.assign (.var nw.wr.x 0 nw.wr.w) nw.c') ++ .assign lv' e' :: out') fo

theorem CombRel.prefix {n : Nat} {W : List Wire} {fi : List Nat} {src out : List CombItem} {fo : List Nat}
    (h : CombRel n W fi src out fo) : ∃ ex, fo = fi ++ ex := by
  induction h with
  | nil W fi => exact ⟨[], by simp⟩
  | assign W fi lv lv' e e' rest out' fo nws W' hnw he hlv hW' hrest ih =>
    obtain ⟨ex, hex⟩ := ih
    exact ⟨nws.map (·.wr.w) ++ ex, by simp [hex]⟩

/-! ## The invariant of the hoisted run -/

/-- The original environment `ρ` (size `n`) and the hoisted one `ρ'` agree below `n`; the
    wires' slots (variables `n ..`) have their declared widths; the wires in `W` hold. -/
def Inv (n : Nat) (fi fo : List Nat) (μ : VB.Mems) (W : List Wire) (ρ ρ' : VB.Env) : Prop :=
  ρ.size = n ∧ ρ'.size = n + fo.length ∧ (∀ y, y < n → ρ'.getD y default = ρ.getD y default) ∧
  (∀ j (hj : j < fo.length), (ρ'.getD (n + j) default).w = fo[j]) ∧
  (∀ wr ∈ W, ρ'.getD wr.x default = ⟨wr.w, wr.c.eval ρ' μ⟩) ∧
  (∀ wr ∈ W, n ≤ wr.x ∧ wr.x < n + fi.length ∧ ∀ y ∈ wr.c.reads, y < n)

theorem lt_n {a b : Nat} (h : a < b) : a < b := h

theorem insert_zero_eq {v : Nat} (old : Val) (x : BitVec v) (h : old.w = v) :
    old.insert 0 x = ⟨v, x⟩ := by
  obtain ⟨w, bv⟩ := old
  simp only at h
  subst h
  simp [Val.insert]

theorem wire_step (M' : Module) (μ : VB.Mems) (kout : Nat → Array Val → Array Val)
    {n : Nat} {fi fo : List Nat} {W : List Wire} {ρ ρ' : VB.Env} (hI : Inv n fi fo μ W ρ ρ')
    (nw : NW) (hx : nw.wr.x = n + fi.length) (hlt : fi.length < fo.length)
    (hwd : fo[fi.length] = nw.wr.w) (hrep : Rep W nw.wr.c nw.c')
    (hreads : ∀ y ∈ nw.wr.c.reads, y < n) :
    Inv n (fi ++ [nw.wr.w]) fo μ (W ++ [nw.wr]) ρ
      (M'.combStep μ kout ρ' (.assign (.var nw.wr.x 0 nw.wr.w) nw.c')) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hI
  have hstep : M'.combStep μ kout ρ' (.assign (.var nw.wr.x 0 nw.wr.w) nw.c') =
      ρ'.modify nw.wr.x (fun v => v.insert 0 (nw.c'.eval ρ' μ)) := by
    simp [Module.combStep, LVal.loc, Loc.writeEnv]
  rw [hstep]
  have hxs : nw.wr.x < ρ'.size := lt_n (by rw [h2, hx]; omega)
  have hget : ∀ y, nw.wr.x ≠ y →
      (ρ'.modify nw.wr.x (fun v => v.insert 0 (nw.c'.eval ρ' μ))).getD y default = ρ'.getD y default := by
    intro y hy; rw [Array.getD_modify' _ _ _ _ _ hxs, if_neg hy]
  have hagree : ∀ y, y < n → (ρ'.modify nw.wr.x (fun v => v.insert 0 (nw.c'.eval ρ' μ))).getD y default
      = ρ'.getD y default := fun y hy => hget y (Nat.ne_of_gt (lt_n (by rw [hx]; omega)))
  have hw0 : (ρ'.getD nw.wr.x default).w = nw.wr.w := by
    have := h4 fi.length hlt
    rw [hx]; rw [← hwd]; exact this
  have hnew : (ρ'.modify nw.wr.x (fun v => v.insert 0 (nw.c'.eval ρ' μ))).getD nw.wr.x default =
      ⟨nw.wr.w, nw.wr.c.eval ρ' μ⟩ := by
    rw [Array.getD_modify' _ _ _ _ _ hxs, if_pos rfl, insert_zero_eq _ _ hw0]
    rw [Rep.eval h5 hrep]
  have hcongr : ∀ (c : VB.Expr nw.wr.w) , (∀ y ∈ c.reads, y < n) →
      c.eval (ρ'.modify nw.wr.x (fun v => v.insert 0 (nw.c'.eval ρ' μ))) μ = c.eval ρ' μ :=
    fun c hc => Expr.eval_congr c _ _ μ (fun y hy => hagree y (hc y hy))
  refine ⟨h1, by simp [h2], fun y hy => ?_, fun j hj => ?_, fun wr hwr => ?_, fun wr hwr => ?_⟩
  · rw [hagree y hy]; exact h3 y hy
  · by_cases hj' : nw.wr.x = n + j
    · have hjf : j = fi.length := by have := hj'; rw [hx] at this; omega
      subst hjf
      rw [← hj', Array.getD_modify' _ _ _ _ _ hxs, if_pos rfl, VB.Val.insert_w]
      exact hw0.trans hwd.symm
    · rw [hget _ hj']; exact h4 j hj
  · rcases List.mem_append.1 hwr with hw | hw
    · obtain ⟨b1, b2, b3⟩ := h6 wr hw
      have hne : nw.wr.x ≠ wr.x := Nat.ne_of_gt (lt_n (by rw [hx]; omega))
      rw [hget _ hne, h5 wr hw, Expr.eval_congr wr.c _ _ μ (fun y hy => hagree y (b3 y hy))]
    · rw [List.mem_singleton] at hw
      subst hw
      rw [hnew, hcongr _ hreads]
  · rcases List.mem_append.1 hwr with hw | hw
    · obtain ⟨b1, b2, b3⟩ := h6 wr hw
      exact ⟨b1, by simp; omega, b3⟩
    · rw [List.mem_singleton] at hw
      subst hw
      exact ⟨by rw [hx]; omega, by rw [hx]; simp, hreads⟩

theorem wires_steps (M' : Module) (μ : VB.Mems) (kout : Nat → Array Val → Array Val) {n : Nat}
    {fo : List Nat} {ρ : VB.Env} :
    ∀ (nws : List NW) {fi : List Nat} {W : List Wire} {ρ' : VB.Env}, Inv n fi fo μ W ρ ρ' →
      NWOk n fi W nws → (∃ ex, fo = fi ++ nws.map (·.wr.w) ++ ex) →
      Inv n (fi ++ nws.map (·.wr.w)) fo μ (W ++ nws.map NW.wr) ρ
        ((nws.map (fun nw => CombItem.assign (.var nw.wr.x 0 nw.wr.w) nw.c')).foldl
          (M'.combStep μ kout) ρ')
  | [], fi, W, ρ', hI, _, _ => by simpa using hI
  | nw :: nws, fi, W, ρ', hI, hnw, ⟨ex, hex⟩ => by
    obtain ⟨hx0, hrep, hrd, hrest⟩ := hnw
    have hlt : fi.length < fo.length := by rw [hex]; simp
    have hwd : fo[fi.length] = nw.wr.w := by
      simp [hex, List.getElem_append]
    have h1 := wire_step M' μ kout hI nw hx0 hlt hwd hrep hrd
    have h2 := wires_steps M' μ kout nws h1 hrest ⟨ex, by rw [hex]; simp⟩
    simpa [List.append_assoc] using h2

theorem assign_step (M M' : Module) (μ : VB.Mems) (kout : Nat → Array Val → Array Val) {n : Nat}
    {fi fo : List Nat} {W : List Wire} {ρ ρ' : VB.Env} (hI : Inv n fi fo μ W ρ ρ')
    (lv lv' : LVal) {w : Nat} (e e' : VB.Expr w) (nws : List NW) (W' : List Wire)
    (hnw : NWOk n fi W nws) (he : Rep (W ++ nws.map NW.wr) e e')
    (hlv : LRep (W ++ nws.map NW.wr) lv lv')
    (hW' : ∀ wr ∈ W', wr ∈ W ++ nws.map NW.wr ∧ ∀ t ∈ lv.target.toList, t ∉ wr.c.reads)
    (hex : ∃ ex, fo = fi ++ nws.map (·.wr.w) ++ ex)
    (hr : ∀ y ∈ lv.reads, y < n) (hr2 : ∀ y ∈ e.reads, y < n) (ht : ∀ y ∈ lv.target.toList, y < n) :
    Inv n (fi ++ nws.map (·.wr.w)) fo μ W'
      (M.combStep μ kout ρ (.assign lv e))
      (M'.combStep μ kout
        ((nws.map (fun nw => CombItem.assign (.var nw.wr.x 0 nw.wr.w) nw.c')).foldl
          (M'.combStep μ kout) ρ') (.assign lv' e')) := by
  have hI1 := wires_steps M' μ kout nws hI hnw hex
  generalize ((nws.map (fun nw => CombItem.assign (.var nw.wr.x 0 nw.wr.w) nw.c')).foldl
    (M'.combStep μ kout) ρ') = ρ1 at hI1 ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hI1
  have hloc : lv'.loc ρ1 μ = lv.loc ρ μ := by
    rw [hlv.loc h5]
    exact LVal.loc_congr lv ρ1 ρ μ (fun y hy => h3 y (hr y hy))
  have hval : e'.eval ρ1 μ = e.eval ρ μ := by
    rw [Rep.eval h5 he]
    exact Expr.eval_congr e ρ1 ρ μ (fun y hy => h3 y (hr2 y hy))
  have hcs : M.combStep μ kout ρ (.assign lv e) = (lv.loc ρ μ).writeEnv (e.eval ρ μ) ρ := rfl
  have hcs' : M'.combStep μ kout ρ1 (.assign lv' e') = (lv.loc ρ μ).writeEnv (e.eval ρ μ) ρ1 := by
    show (lv'.loc ρ1 μ).writeEnv (e'.eval ρ1 μ) ρ1 = _
    rw [hloc, hval]
  rw [hcs, hcs']
  have htgt : (lv.loc ρ μ).tgt = lv.target := LVal.loc_tgt lv ρ μ
  have hfr : ∀ y, y ∉ lv.target.toList →
      ((lv.loc ρ μ).writeEnv (e.eval ρ μ) ρ1).getD y default = ρ1.getD y default := fun y hy =>
    Loc.writeEnv_frame _ _ _ y (by rw [htgt]; exact hy)
  have hbig : ∀ y, n ≤ y → y ∉ lv.target.toList := fun y hy hm => by
    exact absurd (lt_n (ht y hm)) (Nat.not_lt.2 hy)
  refine ⟨by rw [Loc.writeEnv_size, h1], by rw [Loc.writeEnv_size, h2], fun y hy => ?_,
    fun j hj => ?_, fun wr hwr => ?_, fun wr hwr => ?_⟩
  · exact Loc.writeEnv_congr _ _ _ _ y (h3 y hy)
  · rw [hfr _ (hbig (n + j) (Nat.le_add_right _ _))]; exact h4 j hj
  · obtain ⟨hm, hnt⟩ := hW' wr hwr
    obtain ⟨b1, b2, b3⟩ := h6 wr hm
    rw [hfr _ (hbig _ b1), h5 wr hm]
    congr 1
    exact Expr.eval_congr wr.c _ _ μ (fun y hy => (hfr y (fun hh => hnt y hh hy)).symm)
  · exact h6 wr (hW' wr hwr).1

theorem comb_sim (M M' : Module) (μ : VB.Mems) (kout : Nat → Array Val → Array Val) {n : Nat}
    {W : List Wire} {fi : List Nat} {src out : List CombItem} {fo : List Nat}
    (h : CombRel n W fi src out fo) (hR : ∀ it ∈ src, ∀ y ∈ it.vars, y < n)
    {ρ ρ' : VB.Env} (hI : Inv n fi fo μ W ρ ρ') :
    ∃ W', Inv n fo fo μ W' (src.foldl (M.combStep μ kout) ρ) (out.foldl (M'.combStep μ kout) ρ') := by
  induction h generalizing ρ ρ' with
  | nil W fi => exact ⟨W, by simpa using hI⟩
  | assign W fi lv lv' e e' rest out' fo nws W' hnw he hlv hW' hrest ih =>
    obtain ⟨ex, hex⟩ := hrest.prefix
    have hv := hR (.assign lv e) (by simp)
    simp only [CombItem.vars, List.mem_append] at hv
    have hs := assign_step M M' μ kout hI lv lv' e e' nws W' hnw he hlv hW' ⟨ex, by rw [hex]⟩
      (fun y hy => hv y (Or.inl (Or.inl hy))) (fun y hy => hv y (Or.inr hy))
      (fun y hy => hv y (Or.inl (Or.inr hy)))
    simp only [List.foldl_cons, List.foldl_append, List.map_cons, List.foldl_nil]
    exact ih (fun it hit => hR it (List.mem_cons_of_mem _ hit)) hs

/-! ## Clocked statements on agreeing environments -/

theorem Stmt.exec_pagree (μ : VB.Mems) (st : Stmt) (S : List VarId)
    (hS : ∀ x ∈ st.reads ++ st.writes, x ∈ S) :
    ∀ (cur cur' : VB.Env) (pend pend' : VB.Env × VB.Mems),
    Env.agree S cur cur' → Env.agree S pend.1 pend'.1 → pend.2 = pend'.2 →
    Env.agree S (st.exec μ cur pend).1 (st.exec μ cur' pend').1 ∧
    Env.agree S (st.exec μ cur pend).2.1 (st.exec μ cur' pend').2.1 ∧
    (st.exec μ cur pend).2.2 = (st.exec μ cur' pend').2.2 := by
  induction st with
  | skip => intro cur cur' pend pend' h1 h2 h3; exact ⟨h1, h2, h3⟩
  | seq a b iha ihb =>
    intro cur cur' pend pend' h1 h2 h3
    simp only [Stmt.exec]
    obtain ⟨g1, g2, g3⟩ := iha (fun x hx => hS x (by simp only [Stmt.reads, Stmt.writes, List.mem_append] at hx ⊢; grind)) cur cur' pend pend' h1 h2 h3
    exact ihb (fun x hx => hS x (by simp only [Stmt.reads, Stmt.writes, List.mem_append] at hx ⊢; grind)) _ _ _ _ g1 g2 g3
  | ite c t e iht ihe =>
    intro cur cur' pend pend' h1 h2 h3
    have hc : c.eval cur μ = c.eval cur' μ :=
      Expr.eval_congr c cur cur' μ (fun x hx => h1 x (hS x (by simp [Stmt.reads, hx])))
    simp only [Stmt.exec]
    rw [hc]
    split
    · exact iht (fun x hx => hS x (by simp only [Stmt.reads, Stmt.writes, List.mem_append] at hx ⊢; grind)) _ _ _ _ h1 h2 h3
    · exact ihe (fun x hx => hS x (by simp only [Stmt.reads, Stmt.writes, List.mem_append] at hx ⊢; grind)) _ _ _ _ h1 h2 h3
  | assign nb lv e =>
    intro cur cur' pend pend' h1 h2 h3
    have hl : lv.loc cur μ = lv.loc cur' μ :=
      LVal.loc_congr lv cur cur' μ (fun x hx => h1 x (hS x (by simp [Stmt.reads, hx])))
    have he : e.eval cur μ = e.eval cur' μ :=
      Expr.eval_congr e cur cur' μ (fun x hx => h1 x (hS x (by simp [Stmt.reads, hx])))
    cases nb with
    | false =>
      simp only [Stmt.exec]
      rw [hl, he]
      exact ⟨fun y hy => Loc.writeEnv_congr _ _ _ _ _ (h1 y hy), h2, h3⟩
    | true =>
      simp only [Stmt.exec]
      rw [hl, he]
      refine ⟨h1, ?_, ?_⟩
      · cases lv.loc cur' μ with
        | var i lo v => exact fun y hy => Loc.writeEnv_congr _ (Loc.var i lo v) _ _ _ (h2 y hy)
        | mem k a lo v => exact h2
      · cases lv.loc cur' μ with
        | var i lo v => exact h3
        | mem k a lo v => simp only [Loc.write]; rw [h3]

/-! ## Modules -/

/-- `m'` is `m` with sharing: extra wires `fo`, the hoisted items, everything else the same. -/
def HRefs (m : Module) : Prop :=
  (∀ it ∈ m.comb, ∀ x ∈ it.vars, x < m.vars.size) ∧
  (∀ b ∈ m.seq, ∀ x ∈ b.body.reads ++ b.body.writes, x < m.vars.size) ∧
  (∀ x ∈ m.inputs, x < m.vars.size) ∧ (∀ x ∈ m.outputs, x < m.vars.size)

def HoistRel (m m' : Module) : Prop :=
  HRefs m ∧ ∃ fo : List Nat,
    CombRel m.vars.size [] [] m.comb.toList m'.comb.toList fo ∧
    m'.vars.size = m.vars.size + fo.length ∧
    (∀ y, y < m.vars.size → m'.vars.getD y default = m.vars.getD y default) ∧
    (∀ j (hj : j < fo.length), (m'.vars.getD (m.vars.size + j) default).width = fo[j] ∧
      (m'.vars.getD (m.vars.size + j) default).isState = false ∧
      (m'.vars.getD (m.vars.size + j) default).init = none) ∧
    m'.mems = m.mems ∧ m'.inputs = m.inputs ∧ m'.outputs = m.outputs ∧ m'.seq = m.seq

/-- The state of `m` under a state of `m'`: forget the wires. -/
def forget (n : Nat) (s' : FState) : FState :=
  ⟨tab n (fun x => s'.regs.getD x default), s'.mems⟩

theorem envOK_w (m : Module) (ρ : VB.Env) (h : m.envOK ρ) (x : Nat) (hx : x < ρ.size) :
    (ρ.getD x default).w = (m.vars.getD x default).width := by
  rw [Array.getD_of_lt' _ _ _ hx]
  rw [h.2 x hx, Module.vars_getElem!_eq]

theorem start_fold_agree (X X' : Module) (inp : Array Val) (n : Nat) (hin : X'.inputs = X.inputs)
    (hinl : ∀ x ∈ X.inputs, x < n) (hv : ∀ y, y < n → X'.vars.getD y default = X.vars.getD y default) :
    ∀ (js : List Nat) (ρa ρb : VB.Env), ρa.size = n → n ≤ ρb.size → (∀ j ∈ js, j < X.inputs.size) →
      (∀ y, y < n → ρb.getD y default = ρa.getD y default) →
    ((js.foldl (fun ρ j => let x := X'.inputs[j]!; let w := (X'.vars.getD x default).width
        ρ.set! x ⟨w, (inp.getD j (Val.zero w)).get w⟩) ρb).size = ρb.size ∧
     (js.foldl (fun ρ j => let x := X.inputs[j]!; let w := (X.vars.getD x default).width
        ρ.set! x ⟨w, (inp.getD j (Val.zero w)).get w⟩) ρa).size = n ∧
     ∀ y, y < n → (js.foldl (fun ρ j => let x := X'.inputs[j]!; let w := (X'.vars.getD x default).width
        ρ.set! x ⟨w, (inp.getD j (Val.zero w)).get w⟩) ρb).getD y default =
      (js.foldl (fun ρ j => let x := X.inputs[j]!; let w := (X.vars.getD x default).width
        ρ.set! x ⟨w, (inp.getD j (Val.zero w)).get w⟩) ρa).getD y default)
  | [], ρa, ρb, h1, h2, _, h3 => ⟨rfl, h1, h3⟩
  | j :: js, ρa, ρb, h1, h2, hj, h3 => by
    have hjl := hj j (by simp)
    have hx : X.inputs[j]! < n := hinl _ (by
      rw [getElem!_pos X.inputs j hjl]; exact Array.getElem_mem _)
    have hx' : X'.inputs[j]! = X.inputs[j]! := by rw [hin]
    have hw := hv _ hx
    simp only [List.foldl_cons]
    rw [hx', hw]
    generalize hvv : (⟨(X.vars.getD X.inputs[j]! default).width,
      (inp.getD j (Val.zero (X.vars.getD X.inputs[j]! default).width)).get
        (X.vars.getD X.inputs[j]! default).width⟩ : Val) = vv
    have hxa : X.inputs[j]! < ρa.size := by rw [h1]; exact hx
    have hxb : X.inputs[j]! < ρb.size := Nat.lt_of_lt_of_le (lt_n hx) h2
    obtain ⟨r1, r2, r3⟩ := start_fold_agree X X' inp n hin hinl hv js (ρa.set! X.inputs[j]! vv)
      (ρb.set! X.inputs[j]! vv) (by rw [Array.size_set!, h1]) (by rw [Array.size_set!]; exact h2)
      (fun j' hj' => hj j' (by simp [hj'])) (by
        intro y hy
        rw [VB.Array.getD_set!' _ _ _ _ _ hxb, VB.Array.getD_set!' _ _ _ _ _ hxa]
        by_cases hxy : X.inputs[j]! = y
        · simp [hxy]
        · simp only [hxy, if_false]; exact h3 y hy)
    exact ⟨by rw [r1, Array.size_set!], r2, r3⟩

theorem start_inv (m m' : Module) (fo : List Nat) (hin : m'.inputs = m.inputs)
    (hinl : ∀ x ∈ m.inputs, x < m.vars.size) (hsz : m'.vars.size = m.vars.size + fo.length)
    (hv : ∀ y, y < m.vars.size → m'.vars.getD y default = m.vars.getD y default)
    (hf : ∀ j (hj : j < fo.length), (m'.vars.getD (m.vars.size + j) default).width = fo[j])
    (s' : FState) (i : Array Val) :
    Inv m.vars.size [] fo s'.mems [] (m.start (forget m.vars.size s') i) (m'.start s' i) := by
  have hρ := m.start_envOK (forget m.vars.size s') i
  have hρ' := m'.start_envOK s' i
  have hbase : ∀ y, y < m.vars.size →
      (m'.startBase s').getD y default = (m.startBase (forget m.vars.size s')).getD y default := by
    intro y hy
    have hy' : y < m'.vars.size := by omega
    show (m'.restrict s'.regs).getD y default = (m.restrict (forget m.vars.size s').regs).getD y default
    rw [m'.restrict_getD _ _ hy', m.restrict_getD _ _ hy, hv y hy]
    simp only [forget]
    rw [tab_getD _ _ _ _ hy]
    simp only [VB.getD_zero_get]
  have hsb : (m.startBase (forget m.vars.size s')).size = m.vars.size := by simp [Module.startBase]
  have hsb' : (m'.startBase s').size = m'.vars.size := by simp [Module.startBase]
  have hsize : m'.inputs.size = m.inputs.size := by rw [hin]
  have key := start_fold_agree m m' i m.vars.size hin hinl hv (List.range m.inputs.size)
    (m.startBase (forget m.vars.size s')) (m'.startBase s') hsb (by omega)
    (fun j hj => by simpa using hj) hbase
  have hstart : m'.start s' i = (List.range m.inputs.size).foldl (fun ρ j =>
      let x := m'.inputs[j]!; let w := (m'.vars.getD x default).width
      ρ.set! x ⟨w, (i.getD j (Val.zero w)).get w⟩) (m'.startBase s') := by
    unfold Module.start; rw [hsize]; rfl
  have hstart0 : m.start (forget m.vars.size s') i = (List.range m.inputs.size).foldl (fun ρ j =>
      let x := m.inputs[j]!; let w := (m.vars.getD x default).width
      ρ.set! x ⟨w, (i.getD j (Val.zero w)).get w⟩) (m.startBase (forget m.vars.size s')) := by
    unfold Module.start; rfl
  have hwid : ∀ j (hj : j < fo.length),
      ((m'.start s' i).getD (m.vars.size + j) default).w = fo[j] := by
    intro j hj
    have hlt : m.vars.size + j < (m'.start s' i).size := by rw [hρ'.1, hsz]; omega
    rw [envOK_w m' _ hρ' _ hlt]
    exact hf j hj
  have hs1 : (m.start (forget m.vars.size s') i).size = m.vars.size := hρ.1
  have hs2 : (m'.start s' i).size = m.vars.size + fo.length := by rw [hρ'.1, hsz]
  rw [hstart] at hwid hs2
  rw [hstart0] at hs1
  rw [hstart, hstart0]
  obtain ⟨k1, k2, k3⟩ := key
  exact ⟨hs1, hs2, k3, hwid, by simp, by simp⟩

theorem seqNext_agree (X X' : Module) (hs : X'.seq = X.seq) (n : Nat)
    (hb : ∀ b ∈ X.seq, ∀ x ∈ b.body.reads ++ b.body.writes, x < n) (ρ ρ' : VB.Env) (μ : VB.Mems)
    (h : ∀ y, y < n → ρ.getD y default = ρ'.getD y default) :
    (∀ y, y < n → (X.seqNext ρ μ).1.getD y default = (X'.seqNext ρ' μ).1.getD y default) ∧
    (X.seqNext ρ μ).2 = (X'.seqNext ρ' μ).2 := by
  unfold Module.seqNext
  rw [hs, ← Array.foldl_toList, ← Array.foldl_toList]
  have hb' : ∀ b ∈ X.seq.toList, ∀ x ∈ b.body.reads ++ b.body.writes, x < n := fun b hb0 =>
    hb b (Array.mem_toList_iff.1 hb0)
  generalize X.seq.toList = bs at hb'
  have key : ∀ (bs : List SeqBlock), (∀ b ∈ bs, ∀ x ∈ b.body.reads ++ b.body.writes, x < n) →
      ∀ (p p' : VB.Env × VB.Mems), (∀ y, y < n → p.1.getD y default = p'.1.getD y default) → p.2 = p'.2 →
      (∀ y, y < n → (bs.foldl (fun pend b => (b.body.exec μ ρ pend).2) p).1.getD y default =
        (bs.foldl (fun pend b => (b.body.exec μ ρ' pend).2) p').1.getD y default) ∧
      (bs.foldl (fun pend b => (b.body.exec μ ρ pend).2) p).2 =
        (bs.foldl (fun pend b => (b.body.exec μ ρ' pend).2) p').2 := by
    intro bs
    induction bs with
    | nil => intro _ p p' h1 h2; exact ⟨h1, h2⟩
    | cons b bs ih =>
      intro hbs p p' h1 h2
      simp only [List.foldl_cons]
      have := Stmt.exec_pagree μ b.body (List.range n)
        (fun x hx => List.mem_range.2 (hbs b (by simp) x hx)) ρ ρ' p p'
        (fun x hx => h x (List.mem_range.1 hx)) (fun x hx => h1 x (List.mem_range.1 hx)) h2
      exact ih (fun b' hb'' => hbs b' (by simp [hb''])) _ _
        (fun y hy => this.2.1 y (List.mem_range.2 hy)) this.2.2
  exact key bs hb' (ρ, μ) (ρ', μ) h rfl

theorem cyc_inv {m m' : Module} (h : HoistRel m m') (s' : FState) (i : Array Val) :
    ∃ (fo : List Nat) (W' : List Wire), Inv m.vars.size fo fo s'.mems W'
      (m.cycleEnv (fun _ _ => #[]) (forget m.vars.size s') i) (m'.cycleEnv (fun _ _ => #[]) s' i) := by
  obtain ⟨hR, fo, hc, hsz, hv, hf, hmems, hin, hout, hseq⟩ := h
  have hinl : ∀ x ∈ m.inputs, x < m.vars.size := hR.2.2.1
  have h0 := start_inv m m' fo hin hinl hsz hv (fun j hj => (hf j hj).1) s' i
  have hitems : ∀ it ∈ m.comb.toList, ∀ y ∈ it.vars, y < m.vars.size := fun it hit y hy =>
    hR.1 it (Array.mem_toList_iff.1 hit) y hy
  obtain ⟨W', hW'⟩ := comb_sim m m' s'.mems (fun _ _ => #[]) hc hitems h0
  refine ⟨fo, W', ?_⟩
  unfold Module.cycleEnv Module.evalComb
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact hW'

theorem getD_append_left' (a b : Array Val) (y : Nat) (h : y < a.size) :
    (a ++ b).getD y default = a.getD y default := by
  rw [VB.Array.getD_of_lt' _ _ _ (by simp; omega), VB.Array.getD_of_lt' _ _ _ h]
  exact Array.getElem_append_left h

theorem getD_append_right' (a : Array Val) (l : List Nat) (y : Nat) (h : a.size ≤ y)
    (h2 : y - a.size < l.length) :
    (a ++ (l.map fun w => Val.zero w).toArray).getD y default = Val.zero l[y - a.size] := by
  rw [VB.Array.getD_of_lt' _ _ _ (by simp; omega)]
  rw [Array.getElem_append_right h]
  simp

theorem hoistRel_equiv {m m' : Module} (h : HoistRel m m') :
    VB.Mealy.Equiv m'.flatDen m.flatDen := by
  have h0 := h
  obtain ⟨hR, fo, hc, hsz, hv, hf, hmems, hin, hout, hseq⟩ := h0
  refine VB.Mealy.Equiv.of_map (forget m.vars.size) ?_ ?_ ?_ ?_
  · -- outputs
    intro (s' : FState) i
    obtain ⟨fo', W', I⟩ := cyc_inv h s' i
    show m'.readOuts (m'.cycleEnv (fun _ _ => #[]) s' i) =
      m.readOuts (m.cycleEnv (fun _ _ => #[]) (forget m.vars.size s') i)
    unfold Module.readOuts
    rw [hout]
    apply Array.ext
    · simp
    · intro k h1 h2
      simp only [Array.getElem_map]
      have h2' : k < m.outputs.size := by simpa using h2
      have hk : m.outputs[k]'h2' < m.vars.size := hR.2.2.2 _ (Array.getElem_mem h2')
      exact (I.2.2.1 _ hk)
  · -- next state
    intro (s' : FState) i
    obtain ⟨fo', W', I⟩ := cyc_inv h s' i
    have hsa := seqNext_agree m m' hseq m.vars.size
      (fun b hb => hR.2.1 b hb) _ _ s'.mems (fun y hy => (I.2.2.1 y hy).symm)
    show forget m.vars.size (m'.nextF (m'.cycleEnv (fun _ _ => #[]) s' i) s') =
      m.nextF (m.cycleEnv (fun _ _ => #[]) (forget m.vars.size s') i) (forget m.vars.size s')
    unfold Module.nextF forget
    simp only []
    congr 1
    · apply Array.ext_getD' _ _ default
      · simp [tab_size, Module.restrict]
      · intro y
        by_cases hy : y < m.vars.size
        · rw [tab_getD _ _ _ _ hy]
          have hy' : y < m'.vars.size := by omega
          rw [m'.restrict_getD _ _ hy', m.restrict_getD _ _ hy, hv y hy]
          simp only [VB.getD_zero_get]
          rw [(hsa.1 y hy).symm]
          rfl
        · rw [tab_getD_ge _ _ _ _ (by omega)]
          rw [Array.getD_of_ge _ _ _ (by simp [Module.restrict]; omega)]
    · exact hsa.2.symm
  · -- initial states, forwards
    intro (s' : FState) hs'
    obtain ⟨a1, a2, a3, a4⟩ := (okState_iff _ _).1 hs'
    refine (okState_iff _ _).2 ⟨?_, ?_, ?_, ?_⟩
    · simp [forget, tab_size]
    · intro y hy
      simp only [forget]
      rw [tab_getD _ _ _ _ hy, ← hv y hy]
      exact a2 y (by omega)
    · simpa [forget, hmems] using a3
    · intro k hk
      simp only [forget]
      rw [← hmems]; exact a4 k (by rw [hmems]; exact hk)
  · -- initial states, backwards
    intro (t : FState) ht
    obtain ⟨a1, a2, a3, a4⟩ := (okState_iff _ _).1 ht
    refine ⟨⟨t.regs ++ (fo.map (fun w => Val.zero w)).toArray, t.mems⟩, ?_, ?_⟩
    · refine (okState_iff _ _).2 ⟨?_, ?_, ?_, ?_⟩
      · simp [a1, hsz]
      · intro y hy
        by_cases hy0 : y < m.vars.size
        · rw [getD_append_left' _ _ _ (by omega), hv y hy0]; exact a2 y hy0
        · have hj : y - m.vars.size < fo.length := by omega
          rw [getD_append_right' _ _ _ (by omega) (by omega)]
          obtain ⟨f1, f2, f3⟩ := hf (y - m.vars.size) hj
          have e : m.vars.size + (y - m.vars.size) = y := by omega
          rw [e] at f1 f2 f3
          show VOK (m'.vars.getD y default) (Val.zero _) = true
          unfold VOK
          rw [f2, f3, f1]
          simp [VB.Val.zero, a1] <;> exact beq_self_eq_true' _
      · simpa [hmems] using a3
      · intro k hk; rw [hmems] at hk ⊢; exact a4 k hk
    · cases t with
      | mk regs mems =>
        simp only [forget]
        congr 1
        apply Array.ext_getD' _ _ default (by simp [tab_size, a1])
        intro y
        by_cases hy : y < m.vars.size
        · rw [tab_getD _ _ _ _ hy, getD_append_left' _ _ _ (by have := a1; dsimp only at this; omega)]
        · rw [tab_getD_ge _ _ _ _ (by omega), VB.Array.getD_of_ge _ _ _ (by have := a1; dsimp only at this; omega)]

theorem LRep.refl (W : List Wire) (lv : LVal) : LRep W lv lv := by
  cases lv with
  | var x lo v => exact .var x lo v
  | dyn x v o => exact .dyn x v o o (.refl o)
  | mem m a lo v => exact .mem m a a lo v (.refl a)

/-- The relation is not vacuous: sharing nothing is related (for modules of assignments). -/
theorem CombRel.same (n : Nat) (fi : List Nat) :
    ∀ (l : List CombItem), (∀ it ∈ l, ∃ (lv : LVal) (w : Nat) (e : VB.Expr w), it = .assign lv e) →
      CombRel n [] fi l l fi
  | [], _ => .nil [] fi
  | it :: l, h => by
    obtain ⟨lv, w, e, rfl⟩ := h it (by simp)
    have := CombRel.assign (n := n) [] fi lv lv e e l l fi [] [] (by simp [NWOk]) (.refl e)
      (LRep.refl _ lv) (by simp) (by simpa using CombRel.same n fi l (fun it hit => h it (by simp [hit])))
    simpa using this

theorem hoistRel_refl (m : Module) (hR : HRefs m)
    (h : ∀ it ∈ m.comb, ∃ (lv : LVal) (w : Nat) (e : VB.Expr w), it = .assign lv e) :
    HoistRel m m :=
  ⟨hR, [], CombRel.same _ _ _ (fun it hit => h it (Array.mem_toList_iff.1 hit)), by simp,
    fun _ _ => rfl, fun j hj => by simp at hj, rfl, rfl, rfl, rfl⟩

open Classical in
/-- The module the emitter builds from `m`, as a specification: a module related to `m` by
    sharing when there is one (the emitter's `hoist` output is such a module), else `m`. -/
noncomputable def hoistSpec (m : Module) : Module :=
  if h : ∃ m', HoistRel m m' then Classical.choose h else m

/-- **E1.** Subexpression sharing keeps the meaning. -/
theorem hoistSpec_equiv (m : Module) (h : m.insts.size = 0) :
    VB.Mealy.Equiv (hoistSpec m).flatDen m.flatDen := by
  unfold hoistSpec
  split
  · rename_i hex
    exact hoistRel_equiv (Classical.choose_spec hex)
  · exact VB.Mealy.Equiv.refl _

/-- The emitted core, as specified: sharing applied to the direct lowering, is the rule design. -/
theorem lowerShared_spec_correct {S : Sig} (d : Design S) (moduleName : String)
    (h : Lower.Sched.supported d.sched = true) :
    VB.Mealy.Equiv (hoistSpec (Lower.lowerFast d moduleName)).flatDen (Lower.ruleMachine d) := by
  have h1 := hoistSpec_equiv (Lower.lowerFast d moduleName) (by simp [Lower.lowerFast, Lower.assemble])
  exact h1.trans (by rw [Lower.lowerFast_eq]; exact Lower.lower_correct d moduleName h)

end Emit
end XBlue
