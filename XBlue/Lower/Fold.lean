-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import XBlue.Lower.Layout
import XBlue.Lower.Ports

/-!
# Folding the lowered items

The combinational items of a lowered module write distinct variables, and
its clocked statements are nonblocking: this file computes the effect of
folding a list of them (`fold_assign`, `flops_exec`, `exec_seqAll`,
`ports_exec`).
-/

namespace XBlue
namespace Lower

open VB (VarId MemId CombItem Stmt LVal VarDecl MemDecl Val)

variable {S : Sig}

/-! ## Continuous assignments of whole variables -/

/-- `assign o = e` for a variable `o` of width `w`. -/
structure AItem where
  o : Nat
  w : Nat
  e : VB.Expr w

def AItem.item (a : AItem) : CombItem := .assign (.var a.o 0 a.w) a.e

theorem fold_assign (m : VB.Module) (μ : VB.Mems) (kout : Nat → Array Val → Array Val) :
    ∀ (l : List AItem) (ρ : VB.Env), (l.map AItem.o).Nodup →
    (∀ a ∈ l, a.o < ρ.size ∧ (ρ.getD a.o default).w = a.w) →
    (∀ a ∈ l, ∀ x ∈ a.e.reads, x ∉ l.map AItem.o) →
    ((l.map AItem.item).foldl (m.combStep μ kout) ρ).size = ρ.size ∧
    (∀ y, y ∉ l.map AItem.o →
      ((l.map AItem.item).foldl (m.combStep μ kout) ρ).getD y default = ρ.getD y default) ∧
    (∀ a ∈ l, ((l.map AItem.item).foldl (m.combStep μ kout) ρ).getD a.o default =
      ⟨a.w, a.e.eval ρ μ⟩)
  | [], ρ, _, _, _ => ⟨rfl, fun _ _ => rfl, by simp⟩
  | a :: l, ρ, hnd, hsz, hrd => by
    have hstep : m.combStep μ kout ρ (AItem.item a) =
        ρ.modify a.o (fun v => v.insert 0 (a.e.eval ρ μ)) := by
      simp [AItem.item, VB.Module.combStep, VB.LVal.loc, VB.Loc.writeEnv]
    have hsz0 := hsz a (by simp)
    have hnd' : (l.map AItem.o).Nodup := (List.nodup_cons.1 (by simpa using hnd)).2
    have hna : a.o ∉ l.map AItem.o := (List.nodup_cons.1 (by simpa using hnd)).1
    have hsz1 : (ρ.modify a.o (fun v => v.insert 0 (a.e.eval ρ μ))).size = ρ.size := by simp
    have hget : ∀ y, a.o ≠ y →
        (ρ.modify a.o (fun v => v.insert 0 (a.e.eval ρ μ))).getD y default = ρ.getD y default := by
      intro y hy
      rw [bind_getD _ _ _ _ hsz0.1, if_neg hy]
    obtain ⟨r1, r2, r3⟩ := fold_assign m μ kout l
      (ρ.modify a.o (fun v => v.insert 0 (a.e.eval ρ μ))) hnd'
      (by
        intro b hb
        have hne : a.o ≠ b.o := fun h => hna (h ▸ List.mem_map_of_mem hb)
        refine ⟨by rw [hsz1]; exact (hsz b (by simp [hb])).1, ?_⟩
        rw [hget _ hne]; exact (hsz b (by simp [hb])).2)
      (by
        intro b hb x hx
        exact fun h => hrd b (by simp [hb]) x hx (by simp at h ⊢; exact Or.inr h))
    simp only [List.map_cons, List.foldl_cons, hstep]
    refine ⟨by rw [r1, hsz1], ?_, ?_⟩
    · intro y hy
      simp only [List.mem_cons, not_or] at hy
      rw [r2 y hy.2, hget y (Ne.symm hy.1)]
    · intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · rw [r2 _ hna, bind_getD _ _ _ _ hsz0.1, if_pos rfl]
        exact Val.insert_zero_eq _ _ hsz0.2
      · rw [r3 b hb]
        have hb' := hrd b (by simp [hb])
        congr 1
        exact VB.Expr.eval_congr b.e _ _ μ (fun x hx => hget x (fun h => hb' x hx (by simp [h])))

/-! ## Flops -/

theorem regStmt_exec (d : Design S) {w : Nat} (m : Mem S.regs w) (next : VarId) (μ : VB.Mems)
    (ρ : VB.Env) (pend : VB.Env × VB.Mems) :
    (regStmt d m next).exec μ ρ pend =
      (ρ, (pend.1.modify (regId S m.idx) (fun v => v.insert 0
        (if (evVar ρ rstId 1).getLsbD 0 then d.reset.get m else evVar ρ next w)), pend.2)) := by
  unfold regStmt
  rw [exec_ite]
  by_cases h : (evVar ρ rstId 1).getLsbD 0 = true
  · have h' : ((VB.Expr.var rstId 1).eval ρ μ).getLsbD 0 = true := h
    rw [if_pos h', if_pos h]
    simp [Stmt.exec, VB.LVal.loc, VB.Loc.write, VB.Expr.eval]
  · have h' : ¬ ((VB.Expr.var rstId 1).eval ρ μ).getLsbD 0 = true := h
    rw [if_neg h', if_neg h]
    simp [Stmt.exec, VB.LVal.loc, VB.Loc.write, VB.Expr.eval, evVar]

theorem regId_inj {a b : Nat} (h : regId S a = regId S b) : a = b :=
  Nat.add_left_cancel h

/-- The effect of one flop on the pending environment. -/
def flopStep (d : Design S) (ρ : VB.Env) (nx : ∀ w, Mem S.regs w → VarId)
    (p : VB.Env × VB.Mems) (e : Σ w, Mem S.regs w) : VB.Env × VB.Mems :=
  (p.1.modify (regId S e.2.idx) (fun v => v.insert 0
    (if (evVar ρ rstId 1).getLsbD 0 then d.reset.get e.2 else evVar ρ (nx e.1 e.2) e.1)), p.2)

/-- Folding the flops of distinct registers. -/
theorem flops_fold (d : Design S) (ρ : VB.Env) (nx : ∀ w, Mem S.regs w → VarId) :
    ∀ (es : List (Σ w, Mem S.regs w)) (pend : VB.Env × VB.Mems), (es.map (fun e => e.2.idx)).Nodup →
    (∀ e ∈ es, regId S e.2.idx < pend.1.size ∧ (pend.1.getD (regId S e.2.idx) default).w = e.1) →
    let r := es.foldl (flopStep d ρ nx) pend
    r.1.size = pend.1.size ∧ r.2 = pend.2 ∧
    (∀ y, (∀ e ∈ es, regId S e.2.idx ≠ y) → r.1.getD y default = pend.1.getD y default) ∧
    (∀ e ∈ es, r.1.getD (regId S e.2.idx) default = ⟨e.1,
      if (evVar ρ rstId 1).getLsbD 0 then d.reset.get e.2 else evVar ρ (nx e.1 e.2) e.1⟩)
  | [], pend, _, _ => ⟨rfl, rfl, fun _ _ => rfl, by simp⟩
  | e :: es, pend, hnd, hsz => by
    have hnd1 := List.nodup_cons.1 (show (e.2.idx :: es.map (fun e => e.2.idx)).Nodup from hnd)
    have hsz0 := hsz e (by simp)
    have hsz1 : (flopStep d ρ nx pend e).1.size = pend.1.size := by simp [flopStep]
    have hget : ∀ y, regId S e.2.idx ≠ y →
        (flopStep d ρ nx pend e).1.getD y default = pend.1.getD y default := by
      intro y hy
      simp only [flopStep]
      rw [bind_getD _ _ _ _ hsz0.1, if_neg hy]
    have hne : ∀ f ∈ es, regId S e.2.idx ≠ regId S f.2.idx := by
      intro f hf h
      exact hnd1.1 (regId_inj h ▸ List.mem_map_of_mem (f := fun e : (Σ w, Mem S.regs w) => e.2.idx) hf)
    obtain ⟨r1, r2, r3, r4⟩ := flops_fold d ρ nx es (flopStep d ρ nx pend e) hnd1.2
      (by
        intro f hf
        refine ⟨by rw [hsz1]; exact (hsz f (by simp [hf])).1, ?_⟩
        rw [hget _ (hne f hf)]; exact (hsz f (by simp [hf])).2)
    simp only [List.foldl_cons]
    refine ⟨by rw [r1]; exact hsz1, by rw [r2]; rfl, ?_, ?_⟩
    · intro y hy
      rw [r3 y (fun f hf => hy f (by simp [hf]))]
      exact hget y (hy e (by simp))
    · intro f hf
      simp only [List.mem_cons] at hf
      rcases hf with rfl | hf
      · rw [r3 _ (fun g hg => (hne g hg).symm)]
        simp only [flopStep]
        rw [bind_getD _ _ _ _ hsz0.1, if_pos rfl]
        exact Val.insert_zero_eq _ _ hsz0.2
      · exact r4 f hf

theorem flops_exec_eq (d : Design S) (μ : VB.Mems) (ρ : VB.Env) (nx : ∀ w, Mem S.regs w → VarId)
    (es : List (Σ w, Mem S.regs w)) (pend : VB.Env × VB.Mems) :
    es.foldl (fun p e => ((regStmt d e.2 (nx e.1 e.2)).exec μ ρ p).2) pend =
      es.foldl (flopStep d ρ nx) pend := by
  induction es generalizing pend with
  | nil => rfl
  | cons e es ih =>
    simp only [List.foldl_cons]
    rw [regStmt_exec]
    exact ih _

/-! ## Sequencing nonblocking statements -/

theorem exec_seqAll (μ : VB.Mems) (ρ : VB.Env) :
    ∀ (l : List Stmt), (∀ s ∈ l, ∀ p, (s.exec μ ρ p).1 = ρ) → ∀ (pend : VB.Env × VB.Mems),
    (seqAll l).exec μ ρ pend = (ρ, l.foldl (fun p s => (s.exec μ ρ p).2) pend)
  | [], _, pend => rfl
  | [s], h, pend => by
    simp only [seqAll, List.foldl_cons, List.foldl_nil]
    exact Prod.ext (h s (by simp) pend) rfl
  | s :: s' :: rest, h, pend => by
    simp only [seqAll]
    rw [exec_seq, h s (by simp) pend]
    have := exec_seqAll μ ρ (s' :: rest) (fun t ht => h t (by simp at ht ⊢; tauto)) (s.exec μ ρ pend).2
    rw [this]
    rfl

/-! ## Write ports -/

section ports

variable {Γ : List Nat} (vid : ∀ w, Mem Γ w → Nat) (vals : Env Γ) (ρ : VB.Env) (μ : VB.Mems)

/-- The ports' variables hold the ports' signals. -/
def PortsRep {shape : ArrayShape} (ps : List (AW Γ shape)) : Prop :=
  ∀ p ∈ ps, evVar ρ (vid _ p.en) 1 = vals.get p.en ∧
    evVar ρ (vid _ p.idx) shape.1 = vals.get p.idx ∧
    evVar ρ (vid _ p.data) shape.2 = vals.get p.data ∧
    ∀ mk ∈ p.mask, evVar ρ (vid _ mk) (Memory.maskWidth shape.2 shape.granule) = vals.get mk

theorem ports_fold {shape : ArrayShape} (k : MemId) (ps : List (AW Γ shape))
    (hrep : PortsRep vid vals ρ ps) :
    ∀ (pend : VB.Env × VB.Mems) (arr : BitVec (arrayWidth shape)), Shaped shape k pend arr →
    let r := (ps.map (fun p => portStmt shape k (vid _ p.en) (vid _ p.idx) (vid _ p.data)
      (p.mask.map (vid _)))).foldl (fun q st => (st.exec μ ρ q).2) pend
    r.1 = pend.1 ∧ Shaped shape k r (AW.applyAll vals ps arr) ∧ Frame k pend r := by
  induction ps with
  | nil => intro pend arr h; exact ⟨rfl, h, Frame.refl _ _⟩
  | cons p ps ih =>
    intro pend arr h
    obtain ⟨e1, h1, f1⟩ := portStmt_exec' shape k (vid _ p.en) (vid _ p.idx) (vid _ p.data)
      (p.mask.map (vid _)) μ ρ pend arr h
    have hp := hrep p (by simp)
    have hap : Memory.maskedLaneWriteVal shape.granule arr (evVar ρ (vid _ p.en) 1)
        (evVar ρ (vid _ p.idx) shape.1) (evVar ρ (vid _ p.data) shape.2)
        ((p.mask.map (vid _)).map fun x => evVar ρ x (Memory.maskWidth shape.2 shape.granule)) =
        AW.apply vals arr p := by
      simp only [AW.apply]
      rw [hp.1, hp.2.1, hp.2.2.1]
      congr 1
      cases hm : p.mask with
      | none => rfl
      | some mk => simp [hp.2.2.2 mk (by simp [hm])]
    rw [hap] at h1
    obtain ⟨e2, h2, f2⟩ := ih (fun q hq => hrep q (by simp [hq])) _ _ h1
    simp only [List.map_cons, List.foldl_cons, AW.applyAll, List.foldl_cons]
    refine ⟨?_, ?_, f1.trans f2⟩
    · exact e2.trans f1.env
    · exact h2

/-- All arrays' ports, array by array. -/
theorem ports_all (arrw : AWs Γ S.arrs) (arrs0 : Arrays S.arrs)
    (hrep : ∀ s (x : Mem S.arrs s), PortsRep vid vals ρ (arrw.get x)) :
    ∀ (es : List (Σ s, Mem S.arrs s)) (done : List Nat) (pend : VB.Env × VB.Mems),
    (es.map (fun e => e.2.idx)).Nodup → (∀ e ∈ es, e.2.idx ∉ done) →
    (∀ s (x : Mem S.arrs s), Shaped s x.idx pend
      (if x.idx ∈ done then (HList.map2 (fun ps f => AW.applyAll vals ps f) arrw arrs0).get x
        else arrs0.get x)) →
    let r := es.foldl (fun q e => ((arrw.get e.2).map (fun p => portStmt e.1 e.2.idx (vid _ p.en)
      (vid _ p.idx) (vid _ p.data) (p.mask.map (vid _)))).foldl (fun q' st => (st.exec μ ρ q').2) q)
      pend
    r.1 = pend.1 ∧ ∀ s (x : Mem S.arrs s), Shaped s x.idx r
      (if x.idx ∈ done ++ es.map (fun e => e.2.idx) then
        (HList.map2 (fun ps f => AW.applyAll vals ps f) arrw arrs0).get x else arrs0.get x)
  | [], done, pend, _, _, hs => ⟨rfl, by simpa using hs⟩
  | e :: es, done, pend, hnd, hdone, hs => by
    have hnd1 := List.nodup_cons.1 (show (e.2.idx :: es.map (fun e => e.2.idx)).Nodup from hnd)
    have hed : e.2.idx ∉ done := hdone e (by simp)
    obtain ⟨e1, h1, f1⟩ := ports_fold vid vals ρ μ e.2.idx (arrw.get e.2) (hrep e.1 e.2) pend
      (arrs0.get e.2) (by simpa [hed] using hs e.1 e.2)
    have hA : (HList.map2 (fun ps f => AW.applyAll vals ps f) arrw arrs0).get e.2 =
        AW.applyAll vals (arrw.get e.2) (arrs0.get e.2) := by
      rw [HList.get_map2]
    set pend1 := ((arrw.get e.2).map (fun p => portStmt e.1 e.2.idx (vid _ p.en)
      (vid _ p.idx) (vid _ p.data) (p.mask.map (vid _)))).foldl (fun q' st => (st.exec μ ρ q').2) pend
      with hpend1
    obtain ⟨r1, r2⟩ := ports_all arrw arrs0 hrep es (e.2.idx :: done) pend1 hnd1.2
      (by
        intro f hf
        simp only [List.mem_cons, not_or]
        exact ⟨fun h => hnd1.1 (h ▸ List.mem_map_of_mem (f := fun e : (Σ s, Mem S.arrs s) => e.2.idx) hf),
          hdone f (by simp [hf])⟩)
      (by
        intro s x
        by_cases hx : x.idx = e.2.idx
        · have hw : e.1 = s := Mem.width_eq e.2 x hx.symm
          subst hw
          have hxe : x = e.2 := (Mem.eq_of_idx e.2 x hx.symm).symm
          subst hxe
          simp only [List.mem_cons, true_or, if_true]
          rw [hA]
          exact h1
        · have hmem : x.idx ∈ e.2.idx :: done ↔ x.idx ∈ done := by simp [hx]
          simp only [hmem]
          have hold := hs s x
          refine ⟨?_, ?_⟩
          · rw [f1.other _ hx]; exact (hold.packed)
          · rw [f1.size]; exact hold.lt)
    simp only [List.foldl_cons]
    refine ⟨r1.trans e1, ?_⟩
    intro s x
    have := r2 s x
    have hiff : x.idx ∈ (e.2.idx :: done) ++ es.map (fun e => e.2.idx) ↔
        x.idx ∈ done ++ (e :: es).map (fun e => e.2.idx) := by
      simp only [List.mem_append, List.mem_cons, List.map_cons]; tauto
    simpa only [hiff] using this

end ports

end Lower
end XBlue
