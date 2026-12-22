-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import XBlue.Lower
import VB.Proof.WellShaped
import VB.Proof.EvalReads
import VB.Proof.SchedIndep

/-!
# L2: the binds of a lowered block compute the block's signals

`Expr.Ok pv pm e`: every variable read by `e` satisfies `pv` and every
array read by `e` satisfies `pm` (with its word width). The lowering keeps
scalar signals in `VB` variables and array signals in `VB` memories, so a
translated expression is only meaningful when it reads each signal the
right way (`eval_toVB'`).

`blockBody_binds` runs the binds of `blockBody d vid mid k b` and shows
that the clocked statements and outputs it prints see the final signals of
`b.eval`.
-/

namespace XBlue
namespace Lower

open VB (VarId MemId CombItem Stmt LVal VarDecl MemDecl Val)

variable {S : Sig}

/-! ## Expressions that read signals the right way -/


end Lower

namespace Expr

variable {V : Nat → Type}

/-- Variables read satisfy `pv`; arrays read (with word width `dw`) satisfy `pm`. -/
def Ok (pv : ∀ w, V w → Prop) (pm : ∀ mw, V mw → Nat → Prop) : {w : Nat} → Expr V w → Prop
  | _, .const _ => True
  | w, .var v => pv w v
  | _, .binop _ a b => a.Ok pv pm ∧ b.Ok pv pm
  | _, .cmp _ a b => a.Ok pv pm ∧ b.Ok pv pm
  | _, .mulWide a b => a.Ok pv pm ∧ b.Ok pv pm
  | _, .concat a b => a.Ok pv pm ∧ b.Ok pv pm
  | _, .notOp a => a.Ok pv pm
  | _, .slice a _ _ => a.Ok pv pm
  | _, .repeat_ _ a => a.Ok pv pm
  | _, .sext a _ _ => a.Ok pv pm
  | _, .zext a _ _ => a.Ok pv pm
  | _, .mux c t e => c.Ok pv pm ∧ t.Ok pv pm ∧ e.Ok pv pm
  | _, .dynSlice a i _ => a.Ok pv pm ∧ i.Ok pv pm
  | _, .dynUpdate a i v => a.Ok pv pm ∧ i.Ok pv pm ∧ v.Ok pv pm
  | _, @aread _ _ dw mw m i => pm mw m dw ∧ i.Ok pv pm

theorem Ok_mono {pv pv' : ∀ w, V w → Prop} {pm pm' : ∀ mw, V mw → Nat → Prop}
    (hv : ∀ w v, pv w v → pv' w v) (hm : ∀ mw v dw, pm mw v dw → pm' mw v dw)
    {w : Nat} (e : Expr V w) : e.Ok pv pm → e.Ok pv' pm' := by
  induction e <;> simp_all [Ok]

theorem Ok_map {V' : Nat → Type} (g : ∀ w, V w → V' w) (pv : ∀ w, V' w → Prop)
    (pm : ∀ mw, V' mw → Nat → Prop) {w : Nat} (e : Expr V w) :
    (e.map g).Ok pv pm ↔ e.Ok (fun w v => pv w (g w v)) (fun mw v dw => pm mw (g mw v) dw) := by
  induction e <;> simp_all [Ok, Expr.map]

/-- `eval_toVB` for expressions that read each signal the right way: only the
    variables satisfying `pv` need their `VB` variable to hold their value,
    and only the arrays satisfying `pm` need their `VB` memory. -/
theorem eval_toVB' (vid mid : ∀ w, V w → Nat) (σ : ∀ w, V w → BitVec w)
    (pv : ∀ w, V w → Prop) (pm : ∀ mw, V mw → Nat → Prop)
    (ρ : VB.Env) (μ : VB.Mems)
    (hv : ∀ w (v : V w), pv w v → (ρ.getD (vid w v) (VB.Val.zero w)).get w = σ w v)
    (hm : ∀ aw dw mw (v : V mw) (i : BitVec aw), pm mw v dw →
      ((μ.getD (mid mw v) #[]).getD i.toNat (VB.Val.zero dw)).get dw =
        Memory.readVal (dw := dw) (σ mw v) i)
    {w : Nat} (e : Expr V w) (h : e.Ok pv pm) : (e.toVB vid mid).eval ρ μ = e.eval σ := by
  induction e with
  | const v => rfl
  | var v => exact hv _ v h
  | binop op a b iha ihb => simp only [toVB, BinOp.eval_toVB, iha h.1, ihb h.2, eval]
  | cmp op a b iha ihb => simp only [toVB, CmpOp.eval_toVB, iha h.1, ihb h.2, eval]
  | mulWide a b iha ihb => simp only [toVB, VB.Expr.eval, VB.BinOp.eval, iha h.1, ihb h.2, eval]
  | notOp a ih => simp only [toVB, VB.Expr.eval, VB.UnOp.eval, ih h, eval]
  | slice e hi lo ih => simp only [toVB, VB.Expr.eval, ih h, eval]
  | concat a b iha ihb => simp only [toVB, VB.Expr.eval, iha h.1, ihb h.2, eval]; rfl
  | mux c t e ihc iht ihe =>
    simp only [toVB, VB.Expr.eval, ihc h.1, iht h.2.1, ihe h.2.2, eval]
    by_cases hc : c.eval σ = 1#1
    · simp [hc]
    · have : ¬ (c.eval σ).getLsbD 0 = true := fun h' => hc ((getLsbD_zero_iff _).1 h')
      simp only [hc, this, if_false, Bool.false_eq_true]
  | @repeat_ u n e ih =>
    simp only [toVB, VB.Expr.eval, ih h, eval]
    apply BitVec.eq_of_toNat_eq
    have := (BitVec.replicate n (eval σ e)).isLt
    have h2 : 2 ^ (u * n) = 2 ^ (n * u) := by rw [Nat.mul_comm]
    rw [h2] at this
    simp [BitVec.toNat_setWidth, BitVec.toNat_cast, Nat.mod_eq_of_lt this]
  | sext e target hh ih => simp only [toVB, VB.Expr.eval, ih h, eval]
  | zext e target hh ih => simp only [toVB, VB.Expr.eval, ih h, eval]
  | dynSlice arg idx selWidth iha ihi => simp only [toVB, VB.Expr.eval, iha h.1, ihi h.2, eval]
  | dynUpdate arg idx val iha ihi ihv =>
    simp only [toVB, setSliceVB, VB.Expr.eval, VB.BinOp.eval, VB.UnOp.eval, VB.ShOp.eval, iha h.1,
      ihi h.2.1, ihv h.2.2, eval, setSlice]
  | aread memory index ih =>
    simp only [toVB, VB.Expr.eval, ih h.2, eval]; exact hm _ _ _ memory _ h.1

end Expr

namespace Lower

open VB (VarId Val)

variable {S : Sig}

/-- Signal classes, by position in the context: `none` for a scalar signal
    (kept in a `VB` variable), `some dw` for an array signal (kept in a `VB`
    memory of `dw`-bit words). -/
abbrev Cls := Nat → Option Nat

/-- The classes after one more signal (a scalar bound last). -/
def Cls.shift (cls : Cls) : Cls
  | 0 => none
  | i + 1 => cls i

/-- Expression `e` reads scalar signals as variables and array signals as arrays. -/
def ExprOk (cls : Cls) {Γ : List Nat} {w : Nat} (e : Expr (Mem Γ) w) : Prop :=
  e.Ok (fun _ x => cls x.idx = none) (fun _ x dw => cls x.idx = some dw)

/-- Every bind of the block reads its signals the right way, and the signals
    the block returns (registers, wires, port signals) are scalars. -/
def BlockGood (cls : Cls) : {Γ : List Nat} → Block S Γ → Prop
  | _, .ret regs wires _ arrw =>
      (∀ w (m : Mem S.regs w), cls (regs.get m).idx = none) ∧
      (∀ w (m : Mem S.wires w), cls (wires.get m).idx = none) ∧
      (∀ s (m : Mem S.arrs s), ∀ p ∈ arrw.get m, cls p.en.idx = none ∧ cls p.idx.idx = none ∧
        cls p.data.idx = none ∧ ∀ mk ∈ p.mask, cls mk.idx = none)
  | _, .bind e b => ExprOk cls e ∧ BlockGood cls.shift b

/-- Variables not written by the output assignments (`outBase ≤ v < tempId d 0`). -/
def AvoidOut (d : Design S) (v : VarId) : Prop := ¬ (outBase S ≤ v ∧ v < tempId d 0)

theorem Mem.idx_there {Γ : List Nat} {u w : Nat} (x : Mem Γ w) :
    (Mem.there (v := u) x).idx = x.idx + 1 := rfl

theorem bind_getD (ρ : VB.Env) (i y : Nat) (f : Val → Val) (hi : i < ρ.size) (d : Val) :
    (ρ.modify i f).getD y d = if i = y then f (ρ.getD i d) else ρ.getD y d :=
  VB.Array.getD_modify' _ _ _ _ _ hi

theorem Val.insert_zero_eq {v : Nat} (old : Val) (x : BitVec v) (h : old.w = v) :
    old.insert 0 x = ⟨v, x⟩ := by
  obtain ⟨w, bv⟩ := old
  simp only at h
  subst h
  simp [Val.insert]

theorem Val.get_self {w : Nat} (x : BitVec w) : (⟨w, x⟩ : Val).get w = x := by
  simp [Val.get]

/-- A signal's variable holds its value and is not an output variable. -/
def Rep1 (d : Design S) (ρ : VB.Env) {Γ : List Nat} (vid : ∀ w, Mem Γ w → Nat) (vals : Env Γ)
    {w : Nat} (x : Mem Γ w) : Prop :=
  (ρ.getD (vid w x) (Val.zero w)).get w = vals.get x ∧ AvoidOut d (vid w x)

theorem tempId_lt (d : Design S) (k : Nat) : tempId d k < tempId d (k + 1) :=
  Nat.add_lt_add_left (Nat.lt_succ_self k) _

theorem tempId_ge (d : Design S) (k : Nat) : tempId d 0 ≤ tempId d k :=
  Nat.add_le_add_left (Nat.zero_le k) _

/-- **L2.** After the binds of `blockBody d vid mid k b`, run from an
    environment in which every scalar signal is represented and every array
    signal is a memory, the outputs and the clocked statements see the final
    signals of `b.eval vals`. -/
theorem blockBody_binds (d : Design S) (m : VB.Module) (μ : VB.Mems)
    (kout : Nat → Array Val → Array Val) {Γ : List Nat} (b : Block S Γ) :
    ∀ (cls : Cls), BlockGood cls b → ∀ (vid mid : ∀ w, Mem Γ w → Nat) (k : Nat)
      (vals : Env Γ) (ρ : VB.Env),
    (∀ w (x : Mem Γ w), cls x.idx = none →
      (ρ.getD (vid w x) (Val.zero w)).get w = vals.get x) →
    (∀ aw dw mw (x : Mem Γ mw) (i : BitVec aw), cls x.idx = some dw →
      ((μ.getD (mid mw x) #[]).getD i.toNat (Val.zero dw)).get dw =
        Memory.readVal (dw := dw) (vals.get x) i) →
    (∀ w (x : Mem Γ w), cls x.idx = none → vid w x < tempId d k ∧ AvoidOut d (vid w x)) →
    (∀ j (hj : j < (blockBody d vid mid k b).temps.length),
      tempId d (k + j) < ρ.size ∧
      (ρ.getD (tempId d (k + j)) default).w = (blockBody d vid mid k b).temps[j]) →
    ∃ (Γ' : List Nat) (vid' : ∀ w, Mem Γ' w → Nat) (vals' : Env Γ')
      (regs : HList (Mem Γ') S.regs) (wires : HList (Mem Γ') S.wires)
      (arrs : HList (fun s => Mem Γ' (arrayWidth s)) S.arrs) (arrw : AWs Γ' S.arrs),
      b.eval vals = ⟨regs.map (fun x => vals'.get x), wires.map (fun x => vals'.get x),
        arrs.map (fun x => vals'.get x),
        HList.map2 (fun ps f => AW.applyAll vals' ps f) arrw (arrs.map fun x => vals'.get x)⟩ ∧
      (blockBody d vid mid k b).seq = finalStmts d vid' regs arrw ∧
      (blockBody d vid mid k b).outs = outputItems d vid' wires ∧
      (∀ w (x : Mem S.regs w), Rep1 d ((blockBody d vid mid k b).binds.foldl (m.combStep μ kout) ρ)
        vid' vals' (regs.get x)) ∧
      (∀ w (x : Mem S.wires w), Rep1 d ((blockBody d vid mid k b).binds.foldl (m.combStep μ kout) ρ)
        vid' vals' (wires.get x)) ∧
      (∀ s (x : Mem S.arrs s), ∀ p ∈ arrw.get x,
        Rep1 d ((blockBody d vid mid k b).binds.foldl (m.combStep μ kout) ρ) vid' vals' p.en ∧
        Rep1 d ((blockBody d vid mid k b).binds.foldl (m.combStep μ kout) ρ) vid' vals' p.idx ∧
        Rep1 d ((blockBody d vid mid k b).binds.foldl (m.combStep μ kout) ρ) vid' vals' p.data ∧
        ∀ mk ∈ p.mask,
          Rep1 d ((blockBody d vid mid k b).binds.foldl (m.combStep μ kout) ρ) vid' vals' mk) ∧
      ((blockBody d vid mid k b).binds.foldl (m.combStep μ kout) ρ).size = ρ.size ∧
      (∀ y, y < tempId d k →
        ((blockBody d vid mid k b).binds.foldl (m.combStep μ kout) ρ).getD y default =
          ρ.getD y default) := by
  induction b with
  | ret regs wires arrs arrw =>
    intro cls hg vid mid k vals ρ hv hm hvid htemps
    refine ⟨_, vid, vals, regs, wires, arrs, arrw, rfl, rfl, rfl, ?_, ?_, ?_, rfl, fun _ _ => rfl⟩
    · intro w x
      exact ⟨hv _ _ (hg.1 w x), (hvid _ _ (hg.1 w x)).2⟩
    · intro w x
      exact ⟨hv _ _ (hg.2.1 w x), (hvid _ _ (hg.2.1 w x)).2⟩
    · intro s x p hp
      obtain ⟨h1, h2, h3, h4⟩ := hg.2.2 s x p hp
      exact ⟨⟨hv _ _ h1, (hvid _ _ h1).2⟩, ⟨hv _ _ h2, (hvid _ _ h2).2⟩,
        ⟨hv _ _ h3, (hvid _ _ h3).2⟩, fun mk hmk => ⟨hv _ _ (h4 mk hmk), (hvid _ _ (h4 mk hmk)).2⟩⟩
  | @bind Γ u e b ih =>
    intro cls hg vid mid k vals ρ hv hm hvid htemps
    obtain ⟨hge, hgb⟩ := hg
    have ht0 := htemps 0 (by simp [blockBody])
    simp only [blockBody, Nat.add_zero, List.getElem_cons_zero] at ht0
    obtain ⟨htsz, htw⟩ := ht0
    have hval : (e.toVB vid mid).eval ρ μ = e.eval (fun _ m => vals.get m) :=
      Expr.eval_toVB' vid mid (fun _ m => vals.get m) _ _ ρ μ hv
        (fun aw dw mw x i h => hm aw dw mw x i h) e hge
    have hstep : m.combStep μ kout ρ (.assign (.var (tempId d k) 0 u) (e.toVB vid mid)) =
        ρ.modify (tempId d k) (fun v => v.insert 0 (e.eval (fun _ m => vals.get m))) := by
      simp [VB.Module.combStep, VB.LVal.loc, VB.Loc.writeEnv, hval]
    have hsz1 : (ρ.modify (tempId d k) (fun v => v.insert 0 (e.eval (fun _ m => vals.get m)))).size
        = ρ.size := by simp
    have hget : ∀ y, tempId d k ≠ y →
        (ρ.modify (tempId d k) (fun v => v.insert 0 (e.eval (fun _ m => vals.get m)))).getD y
          (Val.zero 0) = ρ.getD y (Val.zero 0) := by
      intro y hy
      rw [bind_getD _ _ _ _ htsz, if_neg hy]
    have hv1 : ∀ w (x : Mem (u :: Γ) w), cls.shift x.idx = none →
        ((ρ.modify (tempId d k) (fun v => v.insert 0 (e.eval (fun _ m => vals.get m)))).getD
          (consId (tempId d k) vid w x) (Val.zero w)).get w =
        (HList.cons (e.eval (fun _ m => vals.get m)) vals).get x := by
      intro w x hx
      cases x with
      | here =>
        show ((ρ.modify _ _).getD (tempId d k) (Val.zero u)).get u = _
        rw [bind_getD _ _ _ _ htsz, if_pos rfl]
        have : ρ.getD (tempId d k) (Val.zero u) = ρ.getD (tempId d k) default := by
          rw [VB.Array.getD_of_lt' _ _ _ htsz, VB.Array.getD_of_lt' _ _ _ htsz]
        rw [this, Val.insert_zero_eq _ _ htw, Val.get_self]; rfl
      | there y =>
        show ((ρ.modify _ _).getD (vid w y) (Val.zero w)).get w = vals.get y
        have hy : cls y.idx = none := hx
        have hne : tempId d k ≠ vid w y := Nat.ne_of_gt (hvid w y hy).1
        rw [bind_getD _ _ _ _ htsz, if_neg hne]
        exact hv w y hy
    have hm1 : ∀ aw dw mw (x : Mem (u :: Γ) mw) (i : BitVec aw), cls.shift x.idx = some dw →
        ((μ.getD (consId 0 mid mw x) #[]).getD i.toNat (Val.zero dw)).get dw =
          Memory.readVal (dw := dw) ((HList.cons (e.eval (fun _ m => vals.get m)) vals).get x) i := by
      intro aw dw mw x i hx
      cases x with
      | here => simp [Cls.shift, Mem.idx] at hx
      | there y => exact hm aw dw mw y i hx
    have hvid1 : ∀ w (x : Mem (u :: Γ) w), cls.shift x.idx = none →
        consId (tempId d k) vid w x < tempId d (k + 1) ∧ AvoidOut d (consId (tempId d k) vid w x) := by
      intro w x hx
      cases x with
      | here =>
        refine ⟨tempId_lt d k, ?_⟩
        intro h
        exact absurd (tempId_ge d k) (Nat.not_le.2 h.2)
      | there y =>
        have := hvid w y hx
        exact ⟨Nat.lt_trans this.1 (tempId_lt d k), this.2⟩
    have htemps1 : ∀ j (hj : j < (blockBody d (consId (tempId d k) vid) (consId 0 mid) (k + 1) b).temps.length),
        tempId d (k + 1 + j) < (ρ.modify (tempId d k) (fun v => v.insert 0 (e.eval (fun _ m => vals.get m)))).size ∧
        ((ρ.modify (tempId d k) (fun v => v.insert 0 (e.eval (fun _ m => vals.get m)))).getD
          (tempId d (k + 1 + j)) default).w =
          (blockBody d (consId (tempId d k) vid) (consId 0 mid) (k + 1) b).temps[j] := by
      intro j hj
      have h := htemps (j + 1) (by simpa [blockBody] using hj)
      have e1 : k + (j + 1) = k + 1 + j := by omega
      rw [e1] at h
      simp only [blockBody, List.getElem_cons_succ] at h
      have hne : tempId d k ≠ tempId d (k + 1 + j) := by
        have : tempId d k < tempId d (k + 1 + j) :=
          Nat.add_lt_add_left (by omega) _
        exact Nat.ne_of_lt this
      refine ⟨by rw [hsz1]; exact h.1, ?_⟩
      rw [bind_getD _ _ _ _ htsz, if_neg hne]
      exact h.2
    obtain ⟨Γ', vid', vals', regs, wires, arrs, arrw, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      ih cls.shift hgb (consId (tempId d k) vid) (consId 0 mid) (k + 1)
        (.cons (e.eval (fun _ m => vals.get m)) vals)
        (ρ.modify (tempId d k) (fun v => v.insert 0 (e.eval (fun _ m => vals.get m))))
        hv1 hm1 hvid1 htemps1
    refine ⟨Γ', vid', vals', regs, wires, arrs, arrw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [Block.eval] using h1
    · simpa [blockBody] using h2
    · simpa [blockBody] using h3
    · simpa [blockBody, hstep] using h4
    · simpa [blockBody, hstep] using h5
    · simpa [blockBody, hstep] using h6
    · simpa [blockBody, hstep, hsz1] using h7
    · intro y hy
      have := h8 y (Nat.lt_trans hy (tempId_lt d k))
      simp only [blockBody, List.foldl_cons, hstep]
      rw [this, bind_getD _ _ _ _ htsz, if_neg (Nat.ne_of_gt hy)]

/-! ## The compiled block reads its signals the right way -/

theorem Mem.idx_inl {R T : List Nat} {w : Nat} (m : Mem R w) : (Mem.inl (S := T) m).idx = m.idx := by
  induction m with
  | here => rfl
  | there m ih => simp only [Mem.inl, Mem.idx, ih]

theorem Mem.idx_inr {T : List Nat} (R : List Nat) {w : Nat} (m : Mem T w) :
    (Mem.inr R m).idx = R.length + m.idx := by
  induction R with
  | nil => simp [Mem.inr]
  | cons r R ih => simp only [Mem.inr, Mem.idx, ih, List.length_cons]; omega

theorem Mem.idx_mapIndex {α β : Type} (f : α → β) {xs : List α} {x : α} (m : Mem xs x) :
    (m.mapIndex f).idx = m.idx := by
  induction m with
  | here => rfl
  | there m ih => simp only [Mem.mapIndex, Mem.idx, ih]

theorem Mem.idx_lt {ι : Type} {ws : List ι} {w : ι} (m : Mem ws w) : m.idx < ws.length := by
  induction m with
  | here => simp [Mem.idx]
  | there m ih => simp only [Mem.idx, List.length_cons]; omega

theorem Mem.getElem?_idx {ι : Type} {ws : List ι} {w : ι} (m : Mem ws w) : ws[m.idx]? = some w := by
  induction m with
  | here => rfl
  | there m ih => simpa [Mem.idx] using ih

theorem HList.forall_set {ι : Type} {f : ι → Type} (Q : ∀ w, f w → Prop) {ws : List ι} {w : ι}
    (xs : HList f ws) (m : Mem ws w) (y : f w)
    (hxs : ∀ w' (m' : Mem ws w'), Q w' (xs.get m')) (hy : Q w y) :
    ∀ w' (m' : Mem ws w'), Q w' ((xs.set m y).get m') := by
  induction m with
  | here =>
    cases xs with
    | cons x xs =>
      intro w' m'
      cases m' with
      | here => exact hy
      | there m' => exact hxs _ (.there m')
  | there m ih =>
    cases xs with
    | cons x xs =>
      intro w' m'
      cases m' with
      | here => exact hxs _ .here
      | there m' => exact ih xs y (fun w' m' => hxs _ (.there m')) hy _ m'

end Lower

section SigMapGood
open Lower
variable {S : Sig}

/-- Port signals are all scalars. -/
def AWGood (cls : Cls) {Γ : List Nat} {s : ArrayShape} (p : AW Γ s) : Prop :=
  cls p.en.idx = none ∧ cls p.idx.idx = none ∧ cls p.data.idx = none ∧ ∀ mk ∈ p.mask, cls mk.idx = none

/-- A signal map names scalar signals by scalar positions, arrays by array positions. -/
def SigMap.Good (cls : Cls) {Γ : List Nat} (μ : SigMap S Γ) : Prop :=
  (∀ w (m : Mem S.regs w), cls (μ.regs.get m).idx = none) ∧
  (∀ w (m : Mem S.wires w), cls (μ.wires.get m).idx = none) ∧
  (∀ w (m : Mem S.inps w), cls (μ.inps.get m).idx = none) ∧
  (∀ s (m : Mem S.arrs s), cls (μ.arrs.get m).idx = some s.2) ∧
  (∀ s (m : Mem S.arrs s), ∀ p ∈ μ.arrw.get m, AWGood cls p)

theorem SigMap.Good.lift {cls cls' : Cls} {Γ Γ' : List Nat} {μ : SigMap S Γ} {l : Lift Γ Γ'}
    (hl : ∀ w (x : Mem Γ w), cls' (l w x).idx = cls x.idx) (h : μ.Good cls) :
    (μ.lift l).Good cls' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w m; simp only [SigMap.lift, HList.get_map]; rw [hl]; exact h1 w m
  · intro w m; simp only [SigMap.lift, HList.get_map]; rw [hl]; exact h2 w m
  · intro w m; simp only [SigMap.lift, HList.get_map]; rw [hl]; exact h3 w m
  · intro s m; simp only [SigMap.lift, HList.get_map]; rw [hl]; exact h4 s m
  · intro s m p hp
    simp only [SigMap.lift, HList.get_map, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨a, b, c, e⟩ := h5 s m q hq
    refine ⟨?_, ?_, ?_, ?_⟩
    · show cls' (l _ q.en).idx = none; rw [hl]; exact a
    · show cls' (l _ q.idx).idx = none; rw [hl]; exact b
    · show cls' (l _ q.data).idx = none; rw [hl]; exact c
    · intro mk hmk
      change mk ∈ q.mask.map (l _) at hmk
      simp only [Option.mem_def, Option.map_eq_some_iff] at hmk
      obtain ⟨mk', hmk', rfl⟩ := hmk
      rw [hl]; exact e mk' hmk'

theorem SigMap.Good.write {cls : Cls} {Γ : List Nat} {μ : SigMap S Γ} (h : μ.Good cls) {w : Nat}
    (d : Dst S w) (x : Mem Γ w) (hx : cls x.idx = none) : (μ.write d x).Good cls := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  cases d with
  | reg m =>
    exact ⟨HList.forall_set (fun _ y => cls y.idx = none) _ m x h1 hx, h2, h3, h4, h5⟩
  | wire m =>
    exact ⟨h1, HList.forall_set (fun _ y => cls y.idx = none) _ m x h2 hx, h3, h4, h5⟩

theorem SigMap.Good.writeArr {cls : Cls} {Γ : List Nat} {μ : SigMap S Γ} (h : μ.Good cls)
    {s : ArrayShape} (m : Mem S.arrs s) (p : AW Γ s) (hp : AWGood cls p) :
    (μ.writeArr m p).Good cls := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, h4, ?_⟩
  exact HList.forall_set (fun _ (l : List (AW Γ _)) => ∀ q ∈ l, AWGood cls q) _ m _ h5
    (by intro q hq; simp only [List.mem_append, List.mem_singleton] at hq
        rcases hq with hq | rfl
        · exact h5 s m q hq
        · exact hp)

theorem SigMap.Good.cur {cls : Cls} {Γ : List Nat} {μ : SigMap S Γ} (h : μ.Good cls) {w : Nat}
    (d : Dst S w) : cls (μ.cur d).idx = none := by
  cases d with
  | reg m => exact h.1 _ m
  | wire m => exact h.2.1 _ m

theorem SigMap.Good.select {cls : Cls} {Γ : List Nat} {a b : SigMap S Γ} (pr pw pa : Nat → Bool)
    (ha : a.Good cls) (hb : b.Good cls) : (SigMap.select pr pw pa a b).Good cls := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5⟩ := hb
  refine ⟨?_, ?_, a3, a4, ?_⟩
  · intro w m; simp only [SigMap.select, HList.get_select]; split
    · exact b1 w m
    · exact a1 w m
  · intro w m; simp only [SigMap.select, HList.get_select]; split
    · exact b2 w m
    · exact a2 w m
  · intro s m; simp only [SigMap.select, HList.get_select]; split
    · exact b5 s m
    · exact a5 s m

end SigMapGood

namespace Lower
variable {S : Sig}
open Lower

/-- A continuation builds good blocks from good signal maps. -/
def ContGood (cls : Cls) {Γ : List Nat} (k : Cont S Γ) : Prop :=
  ∀ Γ' (l : Lift Γ Γ') (cls' : Cls) (μ' : SigMap S Γ'),
    (∀ w (x : Mem Γ w), cls' (l w x).idx = cls x.idx) → μ'.Good cls' → BlockGood cls' (k Γ' l μ')

theorem exprOk_map {cls : Cls} {Γ : List Nat} (μ : SigMap S Γ) (hμ : μ.Good cls) {w : Nat}
    (e : RExpr S w) (he : exprSupported e = true) : ExprOk cls (e.map μ.src) := by
  unfold ExprOk
  rw [Expr.Ok_map]
  have key : e.Ok (fun _ v => Src.isArr v = false) (fun _ v dw => Src.wordOk dw v = true) := by
    induction e <;> simp_all [Expr.Ok, exprSupported]
  refine Expr.Ok_mono ?_ ?_ e key
  · intro w v hv
    cases v with
    | reg m => exact hμ.1 _ m
    | wire m => exact hμ.2.1 _ m
    | inp m => exact hμ.2.2.1 _ m
    | arr m => simp [Src.isArr] at hv
  · intro mw v dw hv
    cases v with
    | reg m => simp [Src.wordOk] at hv
    | wire m => simp [Src.wordOk] at hv
    | inp m => simp [Src.wordOk] at hv
    | arr m =>
      simp only [Src.wordOk, beq_iff_eq] at hv
      subst hv
      exact hμ.2.2.2.1 _ m

theorem compileWrites_good :
    ∀ (ws : List (Write S)) {Γ : List Nat} (cls : Cls) (g : Mem Γ 1) (pre acc : SigMap S Γ)
      (k : Cont S Γ), (∀ wr ∈ ws, exprSupported wr.val = true) → cls g.idx = none →
      pre.Good cls → acc.Good cls → ContGood cls k →
      BlockGood cls (compileWrites g pre acc ws k)
  | [], _, cls, g, pre, acc, k, _, _, _, hacc, hk => hk _ _ cls _ (fun _ _ => rfl) hacc
  | wr :: ws, _, cls, g, pre, acc, k, hws, hg, hpre, hacc, hk => by
    simp only [compileWrites, BlockGood]
    refine ⟨⟨hg, exprOk_map pre hpre _ (hws wr (by simp)), ?_⟩, ?_⟩
    · exact hacc.cur wr.dst
    · refine compileWrites_good ws cls.shift (.there g) _ _ _ (fun w hw => hws w (by simp [hw]))
        hg (hpre.lift (l := fun _ => Mem.there) (fun _ _ => rfl)) ((hacc.lift (l := fun _ => Mem.there) (fun _ _ => rfl)).write wr.dst Mem.here rfl) ?_
      intro Γ' l cls' μ' hl hμ'
      exact hk Γ' _ cls' μ' (fun w x => hl w (.there x)) hμ'

theorem compileArrayWrites_good :
    ∀ (ws : List (ArrayWrite S)) {Γ : List Nat} (cls : Cls) (g : Mem Γ 1) (pre acc : SigMap S Γ)
      (k : Cont S Γ),
      (∀ wr ∈ ws, exprSupported wr.en = true ∧ exprSupported wr.idx = true ∧
        exprSupported wr.data = true ∧ wr.mask.all exprSupported = true) → cls g.idx = none →
      pre.Good cls → acc.Good cls → ContGood cls k →
      BlockGood cls (compileArrayWrites g pre acc ws k)
  | [], _, cls, g, pre, acc, k, _, _, _, hacc, hk => hk _ _ cls _ (fun _ _ => rfl) hacc
  | wr :: ws, _, cls, g, pre, acc, k, hws, hg, hpre, hacc, hk => by
    obtain ⟨h1, h2, h3, h4⟩ := hws wr (by simp)
    simp only [compileArrayWrites, BlockGood]
    have hp1 := hpre.lift (cls' := cls.shift) (l := fun _ => Mem.there (v := 1)) (fun _ _ => rfl)
    have hp2 := hpre.lift (cls' := cls.shift.shift)
      (l := fun _ x => Mem.there (v := wr.shape.1) (Mem.there (v := 1) x)) (fun _ _ => rfl)
    have hp3 := hpre.lift (cls' := cls.shift.shift.shift)
      (l := fun _ x => Mem.there (v := wr.shape.2) (Mem.there (v := wr.shape.1)
        (Mem.there (v := 1) x))) (fun _ _ => rfl)
    have hp4 := hpre.lift (cls' := cls.shift.shift.shift.shift)
      (l := fun _ x => Mem.there (v := Memory.maskWidth wr.shape.2 wr.shape.granule)
        (Mem.there (v := wr.shape.2) (Mem.there (v := wr.shape.1) (Mem.there (v := 1) x))))
      (fun _ _ => rfl)
    have hmask : ∀ {Γ : List Nat} (cls : Cls) (pre : SigMap S Γ), pre.Good cls →
        ExprOk cls ((wr.mask.getD (.const 0)).map pre.src) := by
      intro Γ cls pre hpre
      cases hm : wr.mask with
      | none => simp [Option.getD, Expr.map, ExprOk, Expr.Ok]
      | some e =>
        rw [hm] at h4
        exact exprOk_map pre hpre e (by simpa using h4)
    refine ⟨⟨hg, exprOk_map pre hpre _ h1, trivial⟩, exprOk_map _ hp1 _ h2,
      exprOk_map _ hp2 _ h3, hmask _ _ hp3, ?_⟩
    refine compileArrayWrites_good ws cls.shift.shift.shift.shift
      (.there (.there (.there (.there g)))) _ _ _
      (fun w hw => hws w (by simp [hw])) hg hp4 ?_ ?_
    · refine (hacc.lift (cls' := cls.shift.shift.shift.shift)
        (l := fun _ x => Mem.there (Mem.there (Mem.there (Mem.there x)))) (fun _ _ => rfl)).writeArr
        wr.dst _ ⟨rfl, rfl, rfl, ?_⟩
      intro mk hmk
      simp only [Option.mem_def, Option.map_eq_some_iff] at hmk
      obtain ⟨_, _, rfl⟩ := hmk
      rfl
    · intro Γ' l cls' μ' hl hμ'
      exact hk Γ' _ cls' μ' (fun w x => hl w (.there (.there (.there (.there x))))) hμ'

theorem compileAction_good {Γ : List Nat} (cls : Cls) (a : Action S) (ha : Action.supported a = true)
    (μ : SigMap S Γ) (k : Cont S Γ) (hμ : μ.Good cls) (hk : ContGood cls k) :
    BlockGood cls (compileAction a μ k) := by
  simp only [Action.supported, Bool.and_eq_true, List.all_eq_true] at ha
  obtain ⟨⟨hg, hw⟩, ha⟩ := ha
  simp only [compileAction, BlockGood]
  refine ⟨exprOk_map μ hμ _ hg, ?_⟩
  refine compileWrites_good a.writes cls.shift .here _ _ _ hw rfl
    (hμ.lift (l := fun _ => Mem.there) (fun _ _ => rfl))
    (hμ.lift (l := fun _ => Mem.there) (fun _ _ => rfl)) ?_
  intro Γ' l cls' μ' hl hμ'
  refine compileArrayWrites_good a.arrayWrites cls' (l _ .here) _ μ' _ ?_ (by rw [hl]; rfl)
    ((hμ.lift (l := fun _ => Mem.there) (fun _ _ => rfl)).lift hl) hμ' ?_
  · intro wr hwr
    have := ha wr hwr
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  · intro Γ'' l' cls'' μ'' hl' hμ''
    exact hk Γ'' _ cls'' μ'' (fun w x => by rw [hl' w (l _ (.there x)), hl w (.there x)]; rfl) hμ''

theorem compileSched_good :
    ∀ (sc : Sched S) (_ : Sched.supported sc = true) {Γ : List Nat} (cls : Cls)
      (μ : SigMap S Γ) (k : Cont S Γ), μ.Good cls → ContGood cls k →
      BlockGood cls (compileSched sc μ k)
  | .skip, _, _, cls, μ, k, hμ, hk => hk _ _ cls μ (fun _ _ => rfl) hμ
  | .rule _ a, hsc, _, cls, μ, k, hμ, hk => compileAction_good cls a hsc μ k hμ hk
  | .seq a b, hsc, _, cls, μ, k, hμ, hk => by
    simp only [Sched.supported, Bool.and_eq_true] at hsc
    simp only [compileSched]
    refine compileSched_good a hsc.1 cls μ _ hμ ?_
    intro Γa la cls_a μa hla hμa
    refine compileSched_good b hsc.2 cls_a μa _ hμa ?_
    intro Γb lb cls_b μb hlb hμb
    exact hk Γb _ cls_b μb (fun w x => by rw [hlb, hla]) hμb
  | .par a b, hsc, _, cls, μ, k, hμ, hk => by
    simp only [Sched.supported, Bool.and_eq_true] at hsc
    simp only [compileSched]
    refine compileSched_good a hsc.1 cls μ _ hμ ?_
    intro Γa la cls_a μa hla hμa
    refine compileSched_good b hsc.2 cls_a (μ.lift la) _ (hμ.lift hla) ?_
    intro Γb lb cls_b μb hlb hμb
    exact hk Γb _ cls_b _ (fun w x => by rw [hlb, hla])
      (SigMap.Good.select _ _ _ (hμa.lift hlb) hμb)

/-- The classes of the netlist inputs: registers, inputs and wires are scalars,
    then one array per array of the signature. -/
def clsBase (S : Sig) : Cls := fun i =>
  if i < S.regs.length + (S.inps.length + S.wires.length) then none
  else (S.arrs[i - (S.regs.length + (S.inps.length + S.wires.length))]?).map (·.2)

theorem HList.get_mems {ι : Type} {ws : List ι} {w : ι} (m : Mem ws w) :
    (HList.mems ws).get m = m := by
  induction m with
  | here => rfl
  | there m ih => simp only [HList.mems, HList.get, HList.get_map, ih]

theorem baseMap_good (S : Sig) : (baseMap S).Good (clsBase S) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w m
    simp only [baseMap, HList.get_map, HList.get_mems, clsBase, Mem.idx_inl]
    have := Mem.idx_lt m
    rw [if_pos (by omega)]
  · intro w m
    simp only [baseMap, HList.get_map, HList.get_mems, clsBase, Mem.idx_inl, Mem.idx_inr]
    have := Mem.idx_lt m
    rw [if_pos (by omega)]
  · intro w m
    simp only [baseMap, HList.get_map, HList.get_mems, clsBase, Mem.idx_inl, Mem.idx_inr]
    have := Mem.idx_lt m
    rw [if_pos (by omega)]
  · intro s m
    simp only [baseMap, HList.get_map, HList.get_mems, clsBase, Mem.idx_mapIndex, Mem.idx_inr]
    rw [if_neg (by omega)]
    have e : S.regs.length + (S.inps.length + (S.wires.length + m.idx)) -
        (S.regs.length + (S.inps.length + S.wires.length)) = m.idx := by omega
    rw [e, Mem.getElem?_idx]; rfl
  · intro s m p hp
    simp only [baseMap, HList.get_map] at hp
    cases hp

/-- The compiled netlist of a supported schedule reads every signal the right way. -/
theorem compile_good (sc : Sched S) (h : Sched.supported sc = true) :
    BlockGood (clsBase S) (compile sc) := by
  refine compileSched_good sc h (clsBase S) (baseMap S) _ (baseMap_good S) ?_
  intro Γ' l cls' μ' _ hμ'
  exact ⟨hμ'.1, hμ'.2.1, hμ'.2.2.2.2⟩

end Lower
end XBlue
