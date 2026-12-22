-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

/-
  XBlue.SmallStep.Footprint — computed read/write sets and frame theorems.

  Write sets are the existing static footprints `Sched.regFp / wireFp / arrFp`
  (`Sched.writesFp` lists them). Read sets are computed from syntax:
  `Expr.srcReads`, `Action.reads`, `Sched.reads : Fp` (lists of register,
  wire and array positions; inputs are fixed within a cycle).

  * `Sched.run_congr`: a leaf's effect depends only on its read set — two
    states that agree on what the leaf reads, and on a signal `x`, agree on
    `x` after the leaf.
  * Point frames: a signal no leaf in `[j, j+n)` writes has the same value at
    `point j` and `point (j+n)` (`point_reg_mid`, …), the start value before
    its first writer (`point_reg_start`, …) and the cycle's value after its
    last (`cycle_reg_point`, …).
  * Last writer: `d.lastWriter fp i` (computed); `cycle_reg_last` frames the
    cycle's value to that leaf; `cycle_reg_none` when there is none.
  * Values at points: `eval_point_congr` (an expression has one value on two
    points if nothing between writes what it reads) and `eval_point_mix`
    (read an expression at `point j` against the cycle-start registers and the
    cycle's final wires).

  Every side condition is a `Bool` over the leaves list: `decide` evaluates
  only the leaves it names, never the cycle.
-/
import XBlue.SmallStep.Leaves
import XBlue.Core.ArrayInterface
namespace XBlue

variable {S : Sig}

/-! ### Footprints as lists -/

/-- A set of signal positions (registers, wires, arrays), as lists. -/
structure Fp where
  regs : List Nat := []
  wires : List Nat := []
  arrs : List Nat := []
  deriving Repr, DecidableEq

instance : Append Fp := ⟨fun f g => ⟨f.regs ++ g.regs, f.wires ++ g.wires, f.arrs ++ g.arrs⟩⟩

@[simp] theorem Fp.append_regs (f g : Fp) : (f ++ g).regs = f.regs ++ g.regs := rfl
@[simp] theorem Fp.append_wires (f g : Fp) : (f ++ g).wires = f.wires ++ g.wires := rfl
@[simp] theorem Fp.append_arrs (f g : Fp) : (f ++ g).arrs = f.arrs ++ g.arrs := rfl

/-- `g ⊆ f`. -/
def Fp.Sub (g f : Fp) : Prop :=
  (∀ i ∈ g.regs, i ∈ f.regs) ∧ (∀ i ∈ g.wires, i ∈ f.wires) ∧ (∀ i ∈ g.arrs, i ∈ f.arrs)

theorem Fp.Sub.refl (f : Fp) : f.Sub f := ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩

theorem Fp.Sub.left {f g h : Fp} (s : (f ++ g).Sub h) : f.Sub h :=
  ⟨fun i hi => s.1 i (List.mem_append_left _ hi), fun i hi => s.2.1 i (List.mem_append_left _ hi),
    fun i hi => s.2.2 i (List.mem_append_left _ hi)⟩

theorem Fp.Sub.right {f g h : Fp} (s : (f ++ g).Sub h) : g.Sub h :=
  ⟨fun i hi => s.1 i (List.mem_append_right _ hi), fun i hi => s.2.1 i (List.mem_append_right _ hi),
    fun i hi => s.2.2 i (List.mem_append_right _ hi)⟩

/-- The positions a source names. -/
def Src.fp : {w : Nat} → Src S w → Fp
  | _, .reg m => ⟨[m.idx], [], []⟩
  | _, .wire m => ⟨[], [m.idx], []⟩
  | _, .inp _ => {}
  | _, .arr m => ⟨[], [], [m.idx]⟩

/-- The read set of an expression. -/
def Expr.srcReads : {w : Nat} → Expr (Src S) w → Fp
  | _, .const _ => {}
  | _, .var v => v.fp
  | _, .binop _ a b => a.srcReads ++ b.srcReads
  | _, .cmp _ a b => a.srcReads ++ b.srcReads
  | _, .mulWide a b => a.srcReads ++ b.srcReads
  | _, .notOp a => a.srcReads
  | _, .slice e _ _ => e.srcReads
  | _, .concat a b => a.srcReads ++ b.srcReads
  | _, .mux c t e => c.srcReads ++ t.srcReads ++ e.srcReads
  | _, .repeat_ _ e => e.srcReads
  | _, .sext e _ _ => e.srcReads
  | _, .zext e _ _ => e.srcReads
  | _, .dynSlice a i _ => a.srcReads ++ i.srcReads
  | _, .dynUpdate a i v => a.srcReads ++ i.srcReads ++ v.srcReads
  | _, .aread m i => m.fp ++ i.srcReads

def Write.readsList : List (Write S) → Fp
  | [] => {}
  | wr :: ws => wr.val.srcReads ++ Write.readsList ws

def ArrayWrite.reads (wr : ArrayWrite S) : Fp :=
  wr.en.srcReads ++ wr.idx.srcReads ++ wr.data.srcReads ++
    (match wr.mask with | some e => e.srcReads | none => {})

def ArrayWrite.readsList : List (ArrayWrite S) → Fp
  | [] => {}
  | wr :: ws => wr.reads ++ ArrayWrite.readsList ws

/-- Everything an action reads: its guard, write values and write ports. -/
def Action.reads (a : Action S) : Fp :=
  a.guard.srcReads ++ Write.readsList a.writes ++ ArrayWrite.readsList a.arrayWrites

/-- Everything a schedule (a leaf) reads. -/
def Sched.reads : Sched S → Fp
  | .skip => {}
  | .rule _ a => a.reads
  | .seq a b => a.reads ++ b.reads
  | .par a b => a.reads ++ b.reads

/-- The write set of a schedule among the first `nr`/`nw`/`na` positions
    (the static footprints as lists, for display and generators). -/
def Sched.writesFp (sc : Sched S) : Fp :=
  ⟨(List.range S.regs.length).filter sc.regFp, (List.range S.wires.length).filter sc.wireFp,
    (List.range S.arrs.length).filter sc.arrFp⟩

/-! ### Agreement on a read set -/

/-- Two states agree on every position of `f`. -/
structure SameOn (f : Fp) (s t : State S) : Prop where
  regs : ∀ {w : Nat} (m : Mem S.regs w), m.idx ∈ f.regs → s.regs.get m = t.regs.get m
  wires : ∀ {w : Nat} (m : Mem S.wires w), m.idx ∈ f.wires → s.wires.get m = t.wires.get m
  arrs : ∀ {sh : ArrayShape} (m : Mem S.arrs sh), m.idx ∈ f.arrs → s.arrs.get m = t.arrs.get m

theorem SameOn.mono {f g : Fp} {s t : State S} (h : SameOn f s t) (sub : g.Sub f) : SameOn g s t :=
  ⟨fun m hm => h.regs m (sub.1 _ hm), fun m hm => h.wires m (sub.2.1 _ hm),
    fun m hm => h.arrs m (sub.2.2 _ hm)⟩

theorem SameOn.left {f g : Fp} {s t : State S} (h : SameOn (f ++ g) s t) : SameOn f s t :=
  h.mono (Fp.Sub.left (Fp.Sub.refl _))

theorem SameOn.right {f g : Fp} {s t : State S} (h : SameOn (f ++ g) s t) : SameOn g s t :=
  h.mono (Fp.Sub.right (Fp.Sub.refl _))

/-- **Expressions depend only on their read set.** -/
theorem Expr.eval_sameOn {s t : State S} (inp : Env S.inps) :
    ∀ {w : Nat} (e : Expr (Src S) w), SameOn e.srcReads s t → e.eval (s.read inp) = e.eval (t.read inp) := by
  have src : ∀ {w : Nat} (v : Src S w), SameOn v.fp s t → s.read inp w v = t.read inp w v := by
    intro w v h
    cases v with
    | reg m => exact h.regs m (by simp [Src.fp])
    | wire m => exact h.wires m (by simp [Src.fp])
    | inp m => rfl
    | arr m => exact h.arrs m (by simp [Src.fp])
  intro w e
  induction e with
  | const v => intro _; rfl
  | var v => intro h; exact src v h
  | binop op a b iha ihb => intro h; simp only [Expr.eval, iha h.left, ihb h.right]
  | cmp op a b iha ihb => intro h; simp only [Expr.eval, iha h.left, ihb h.right]
  | mulWide a b iha ihb => intro h; simp only [Expr.eval, iha h.left, ihb h.right]
  | notOp a iha => intro h; simp only [Expr.eval, iha h]
  | slice e hi lo ih => intro h; simp only [Expr.eval, ih h]
  | concat a b iha ihb => intro h; simp only [Expr.eval, iha h.left, ihb h.right]
  | mux c a b ihc iha ihb =>
    intro h; simp only [Expr.eval, ihc h.left.left, iha h.left.right, ihb h.right]
  | repeat_ n e ih => intro h; simp only [Expr.eval, ih h]
  | sext e t hh ih => intro h; simp only [Expr.eval, ih h]
  | zext e t hh ih => intro h; simp only [Expr.eval, ih h]
  | dynSlice a i sw iha ihi => intro h; simp only [Expr.eval, iha h.left, ihi h.right]
  | dynUpdate a i v iha ihi ihv =>
    intro h; simp only [Expr.eval, iha h.left.left, ihi h.left.right, ihv h.right]
  | aread m i ih => intro h; simp only [Expr.eval, ih h.right, src m h.left]

/-! ### A leaf depends only on its read set -/

theorem HList.get_set_congr {ι : Type} {f : ι → Type} {ws : List ι} {w w' : ι}
    (xs ys : HList f ws) (m' : Mem ws w') (y y' : f w') (m : Mem ws w)
    (hxy : xs.get m = ys.get m) (hy : m'.idx = m.idx → y = y') :
    (xs.set m' y).get m = (ys.set m' y').get m := by
  by_cases hi : m'.idx = m.idx
  · obtain ⟨he, hh⟩ := Mem.eq_of_idx m' m hi
    cases he; cases hh
    simp only [HList.get_set_same, hy hi]
  · rw [HList.get_set_ne _ _ _ _ hi, HList.get_set_ne _ _ _ _ hi]; exact hxy

/-- `x` agrees in `s`, `t` ⇒ agrees in `s'`, `t'`, for every register, wire, array. -/
structure Pres (s t s' t' : State S) : Prop where
  regs : ∀ {w : Nat} (m : Mem S.regs w), s.regs.get m = t.regs.get m → s'.regs.get m = t'.regs.get m
  wires : ∀ {w : Nat} (m : Mem S.wires w), s.wires.get m = t.wires.get m → s'.wires.get m = t'.wires.get m
  next : ∀ {sh : ArrayShape} (m : Mem S.arrs sh), s.next.get m = t.next.get m → s'.next.get m = t'.next.get m

theorem writesIf_pres (c : Bool) {pre pre' : State S} (inp : Env S.inps) :
    ∀ (ws : List (Write S)), SameOn (Write.readsList ws) pre pre' → ∀ (t t' : State S),
      (∀ {w : Nat} (m : Mem S.regs w), t.regs.get m = t'.regs.get m →
        (writesIf c pre inp ws t).regs.get m = (writesIf c pre' inp ws t').regs.get m) ∧
      (∀ {w : Nat} (m : Mem S.wires w), t.wires.get m = t'.wires.get m →
        (writesIf c pre inp ws t).wires.get m = (writesIf c pre' inp ws t').wires.get m)
  | [], _, _, _ => ⟨fun _ h => h, fun _ h => h⟩
  | wr :: ws, hag, t, t' => by
    have ih := writesIf_pres c inp ws hag.right
    have hv : wr.val.eval (pre.read inp) = wr.val.eval (pre'.read inp) := Expr.eval_sameOn inp _ hag.left
    rcases wr with ⟨u, dst, val⟩
    cases dst with
    | reg m' =>
      refine ⟨fun m hm => (ih _ _).1 m ?_, fun m hm => (ih _ _).2 m hm⟩
      refine HList.get_set_congr _ _ m' _ _ m hm (fun hi => ?_)
      cases c
      · obtain ⟨he, hh⟩ := Mem.eq_of_idx m' m hi
        cases he; cases hh; exact hm
      · exact hv
    | wire m' =>
      refine ⟨fun m hm => (ih _ _).1 m hm, fun m hm => (ih _ _).2 m ?_⟩
      refine HList.get_set_congr _ _ m' _ _ m hm (fun hi => ?_)
      cases c
      · obtain ⟨he, hh⟩ := Mem.eq_of_idx m' m hi
        cases he; cases hh; exact hm
      · exact hv

theorem arrayWritesIf_pres (c : Bool) {pre pre' : State S} (inp : Env S.inps) :
    ∀ (ws : List (ArrayWrite S)), SameOn (ArrayWrite.readsList ws) pre pre' → ∀ (t t' : State S)
      {sh : ArrayShape} (m : Mem S.arrs sh), t.next.get m = t'.next.get m →
        (arrayWritesIf c pre inp ws t).next.get m = (arrayWritesIf c pre' inp ws t').next.get m
  | [], _, _, _, _, _, h => h
  | wr :: ws, hag, t, t', sh, m, hm => by
    refine arrayWritesIf_pres c inp ws hag.right _ _ m ?_
    have hr : SameOn wr.reads pre pre' := hag.left
    have he : wr.en.eval (pre.read inp) = wr.en.eval (pre'.read inp) :=
      Expr.eval_sameOn inp _ hr.left.left.left
    have hi : wr.idx.eval (pre.read inp) = wr.idx.eval (pre'.read inp) :=
      Expr.eval_sameOn inp _ hr.left.left.right
    have hd : wr.data.eval (pre.read inp) = wr.data.eval (pre'.read inp) :=
      Expr.eval_sameOn inp _ hr.left.right
    have hk : wr.mask.map (fun e => e.eval (pre.read inp)) = wr.mask.map (fun e => e.eval (pre'.read inp)) := by
      have hmk := hr.right
      revert hmk
      cases wr.mask with
      | none => intro _; rfl
      | some e => intro hmk; simp only [Option.map_some, Expr.eval_sameOn inp e hmk]
    simp only [ArrayWrite.apply]
    refine HList.get_set_congr _ _ wr.dst _ _ m hm (fun hx => ?_)
    obtain ⟨hw, hh⟩ := Mem.eq_of_idx wr.dst m hx
    have ht : t.next.get wr.dst = t'.next.get wr.dst := by cases hw; cases hh; exact hm
    rw [ht, he, hi, hd, hk]

theorem Action.step_pres (a : Action S) (inp : Env S.inps) {s t : State S} (h : SameOn a.reads s t) :
    Pres s t (a.step inp s) (a.step inp t) := by
  have hf : a.fires inp s = a.fires inp t := by
    simp only [Action.fires, Expr.eval_sameOn inp a.guard h.left.left]
  have hw := writesIf_pres (a.fires inp s) inp a.writes h.left.right s t
  refine ⟨fun m hm => ?_, fun m hm => ?_, fun m hm => ?_⟩
  · simp only [Action.step]; rw [← hf]; exact hw.1 m hm
  · simp only [Action.step]; rw [← hf]; exact hw.2 m hm
  · rw [Action.step_next, Action.step_next, ← hf]
    exact arrayWritesIf_pres _ inp a.arrayWrites h.right s t m hm

theorem SameOn.of_pres {f : Fp} {s t s' t' : State S} (h : SameOn f s t) (p : Pres s t s' t')
    (hs : s'.arrs = s.arrs) (ht : t'.arrs = t.arrs) : SameOn f s' t' :=
  ⟨fun m hm => p.regs m (h.regs m hm), fun m hm => p.wires m (h.wires m hm),
    fun m hm => by rw [hs, ht]; exact h.arrs m hm⟩

/-- **A schedule (leaf) depends only on its read set**: from two states that
    agree on what it reads, every signal that agreed before agrees after. -/
theorem Sched.run_pres (inp : Env S.inps) :
    ∀ (sc : Sched S) {f : Fp} {s t : State S}, sc.reads.Sub f → SameOn f s t →
      Pres s t (sc.run inp s) (sc.run inp t)
  | .skip, _, _, _, _, _ => ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
  | .rule _ a, _, _, _, sub, h => Action.step_pres a inp (h.mono sub)
  | .seq a b, _, s, t, sub, h => by
    have pa := Sched.run_pres inp a sub.left h
    have pb := Sched.run_pres inp b sub.right
      (h.of_pres pa (Sched.run_arrs a inp s) (Sched.run_arrs a inp t))
    exact ⟨fun m hm => pb.regs m (pa.regs m hm), fun m hm => pb.wires m (pa.wires m hm),
      fun m hm => pb.next m (pa.next m hm)⟩
  | .par a b, _, _, _, sub, h => by
    have pa := Sched.run_pres inp a sub.left h
    have pb := Sched.run_pres inp b sub.right h
    refine ⟨fun m hm => ?_, fun m hm => ?_, fun m hm => ?_⟩
    · simp only [Sched.run, State.select, HList.get_select]
      split
      · exact pb.regs m hm
      · exact pa.regs m hm
    · simp only [Sched.run, State.select, HList.get_select]
      split
      · exact pb.wires m hm
      · exact pa.wires m hm
    · simp only [Sched.run, State.select, HList.get_select]
      split
      · exact pb.next m hm
      · exact pa.next m hm

/-- The leaf form: agreement on `L.reads` and on the register `m` gives the same `m` after `L`. -/
theorem Sched.run_reg_congr (L : Sched S) (inp : Env S.inps) {s t : State S} (h : SameOn L.reads s t)
    {w : Nat} (m : Mem S.regs w) (hm : s.regs.get m = t.regs.get m) :
    (L.run inp s).regs.get m = (L.run inp t).regs.get m :=
  (Sched.run_pres inp L (Fp.Sub.refl _) h).regs m hm

theorem Sched.run_wire_congr (L : Sched S) (inp : Env S.inps) {s t : State S} (h : SameOn L.reads s t)
    {w : Nat} (m : Mem S.wires w) (hm : s.wires.get m = t.wires.get m) :
    (L.run inp s).wires.get m = (L.run inp t).wires.get m :=
  (Sched.run_pres inp L (Fp.Sub.refl _) h).wires m hm

theorem Sched.run_next_congr (L : Sched S) (inp : Env S.inps) {s t : State S} (h : SameOn L.reads s t)
    {sh : ArrayShape} (m : Mem S.arrs sh) (hm : s.next.get m = t.next.get m) :
    (L.run inp s).next.get m = (L.run inp t).next.get m :=
  (Sched.run_pres inp L (Fp.Sub.refl _) h).next m hm

/-! ### Frames over runs of leaves -/

namespace Sched

theorem runList_reg_frame (inp : Env S.inps) {w : Nat} (m : Mem S.regs w) :
    ∀ (ls : List (Sched S)) (s : State S), ls.any (fun L => L.regFp m.idx) = false →
      (runList inp ls s).regs.get m = s.regs.get m
  | [], _, _ => rfl
  | L :: ls, s, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rw [runList_cons, runList_reg_frame inp m ls _ h.2, Sched.reg_frame L inp s m h.1]

theorem runList_wire_frame (inp : Env S.inps) {w : Nat} (m : Mem S.wires w) :
    ∀ (ls : List (Sched S)) (s : State S), ls.any (fun L => L.wireFp m.idx) = false →
      (runList inp ls s).wires.get m = s.wires.get m
  | [], _, _ => rfl
  | L :: ls, s, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rw [runList_cons, runList_wire_frame inp m ls _ h.2, Sched.wire_frame L inp s m h.1]

theorem runList_next_frame (inp : Env S.inps) {sh : ArrayShape} (m : Mem S.arrs sh) :
    ∀ (ls : List (Sched S)) (s : State S), ls.any (fun L => L.arrFp m.idx) = false →
      (runList inp ls s).next.get m = s.next.get m
  | [], _, _ => rfl
  | L :: ls, s, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rw [runList_cons, runList_next_frame inp m ls _ h.2, Sched.arr_frame L inp s m h.1]

theorem runList_arrs (inp : Env S.inps) :
    ∀ (ls : List (Sched S)) (s : State S), (runList inp ls s).arrs = s.arrs
  | [], _ => rfl
  | L :: ls, s => by rw [runList_cons, runList_arrs inp ls, Sched.run_arrs]

end Sched

/-! ### Which leaves write a position (computed) -/

/-- Index of the last element satisfying `p`. -/
def lastIdx {α : Type} (p : α → Bool) : List α → Option Nat
  | [] => none
  | x :: xs => match lastIdx p xs with
    | some k => some (k + 1)
    | none => if p x then some 0 else none

theorem lastIdx_none {α : Type} (p : α → Bool) :
    ∀ (l : List α), lastIdx p l = none → l.any p = false
  | [], _ => rfl
  | x :: xs, h => by
    simp only [lastIdx] at h
    split at h
    · simp at h
    · rename_i hn
      split at h
      · simp at h
      · rename_i hx
        simp only [List.any_cons, Bool.or_eq_false_iff]
        exact ⟨by simpa using hx, lastIdx_none p xs hn⟩

theorem lastIdx_some {α : Type} (p : α → Bool) :
    ∀ (l : List α) (j : Nat), lastIdx p l = some j →
      ∃ h : j < l.length, p l[j] = true ∧ (l.drop (j + 1)).any p = false
  | [], _, h => by simp [lastIdx] at h
  | x :: xs, j, h => by
    simp only [lastIdx] at h
    split at h
    · rename_i k hk
      injection h with h; subst h
      obtain ⟨hl, hp, hd⟩ := lastIdx_some p xs k hk
      exact ⟨by simp; omega, by simpa using hp, by simpa using hd⟩
    · rename_i hn
      split at h
      · rename_i hx
        injection h with h; subst h
        exact ⟨by simp, by simpa using hx, by simpa using lastIdx_none p xs hn⟩
      · simp at h

/-- Index of the first element satisfying `p`. -/
def firstIdx {α : Type} (p : α → Bool) : List α → Option Nat
  | [] => none
  | x :: xs => if p x then some 0 else (firstIdx p xs).map (· + 1)

theorem firstIdx_take {α : Type} (p : α → Bool) :
    ∀ (l : List α) (k : Nat), (match firstIdx p l with | none => true | some j => decide (k ≤ j)) = true →
      (l.take k).any p = false
  | [], _, _ => by simp
  | _ :: _, 0, _ => by simp
  | x :: xs, k + 1, h => by
    simp only [firstIdx] at h
    by_cases hx : p x = true
    · simp [hx] at h
    · rw [if_neg hx] at h
      simp only [List.take_succ_cons, List.any_cons, Bool.or_eq_false_iff]
      refine ⟨by simpa using hx, firstIdx_take p xs k ?_⟩
      cases hf : firstIdx p xs with
      | none => rfl
      | some j => rw [hf] at h; simpa using h

namespace Design

variable (d : Design S) (inp : Env S.inps) (regs : Env S.regs) (arrs : Arrays S.arrs)

/-- Does a leaf among `j .. j+n-1` write position `i` (footprint `fp`)? -/
def writesIn (fp : Sched S → Nat → Bool) (j n i : Nat) : Bool :=
  ((d.leaves.drop j).take n).any (fun L => fp L i)

/-- Does a leaf before `k` write `i`? -/
def writesBefore (fp : Sched S → Nat → Bool) (k i : Nat) : Bool :=
  (d.leaves.take k).any (fun L => fp L i)

/-- Does a leaf from `j` on write `i`? -/
def writesFrom (fp : Sched S → Nat → Bool) (j i : Nat) : Bool :=
  (d.leaves.drop j).any (fun L => fp L i)

/-- The last leaf writing `i`, if any. -/
def lastWriter (fp : Sched S → Nat → Bool) (i : Nat) : Option Nat :=
  lastIdx (fun L => fp L i) d.leaves

/-! #### Values at points -/

@[simp] theorem point_arrs (k : Nat) : (d.point k inp regs arrs).arrs = arrs := by
  unfold point; rw [Sched.runList_arrs]; rfl

theorem point_reg_mid (j n : Nat) {w : Nat} (m : Mem S.regs w)
    (h : d.writesIn Sched.regFp j n m.idx = false) :
    (d.point (j + n) inp regs arrs).regs.get m = (d.point j inp regs arrs).regs.get m := by
  rw [point_add]; exact Sched.runList_reg_frame inp m _ _ h

theorem point_wire_mid (j n : Nat) {w : Nat} (m : Mem S.wires w)
    (h : d.writesIn Sched.wireFp j n m.idx = false) :
    (d.point (j + n) inp regs arrs).wires.get m = (d.point j inp regs arrs).wires.get m := by
  rw [point_add]; exact Sched.runList_wire_frame inp m _ _ h

theorem point_next_mid (j n : Nat) {sh : ArrayShape} (m : Mem S.arrs sh)
    (h : d.writesIn Sched.arrFp j n m.idx = false) :
    (d.point (j + n) inp regs arrs).next.get m = (d.point j inp regs arrs).next.get m := by
  rw [point_add]; exact Sched.runList_next_frame inp m _ _ h

theorem point_reg_start (k : Nat) {w : Nat} (m : Mem S.regs w)
    (h : d.writesBefore Sched.regFp k m.idx = false) :
    (d.point k inp regs arrs).regs.get m = regs.get m :=
  Sched.runList_reg_frame inp m _ _ h

theorem point_wire_start (k : Nat) {w : Nat} (m : Mem S.wires w)
    (h : d.writesBefore Sched.wireFp k m.idx = false) :
    (d.point k inp regs arrs).wires.get m = d.wireInit.get m :=
  Sched.runList_wire_frame inp m _ _ h

theorem point_next_start (k : Nat) {sh : ArrayShape} (m : Mem S.arrs sh)
    (h : d.writesBefore Sched.arrFp k m.idx = false) :
    (d.point k inp regs arrs).next.get m = arrs.get m :=
  Sched.runList_next_frame inp m _ _ h

theorem cycle_reg_point (j : Nat) {w : Nat} (m : Mem S.regs w)
    (h : d.writesFrom Sched.regFp j m.idx = false) :
    (d.cycle inp regs arrs).regs.get m = (d.point j inp regs arrs).regs.get m := by
  rw [cycle_eq_rest d inp regs arrs j]; exact Sched.runList_reg_frame inp m _ _ h

theorem cycle_wire_point (j : Nat) {w : Nat} (m : Mem S.wires w)
    (h : d.writesFrom Sched.wireFp j m.idx = false) :
    (d.cycle inp regs arrs).wires.get m = (d.point j inp regs arrs).wires.get m := by
  rw [cycle_eq_rest d inp regs arrs j]; exact Sched.runList_wire_frame inp m _ _ h

theorem cycle_next_point (j : Nat) {sh : ArrayShape} (m : Mem S.arrs sh)
    (h : d.writesFrom Sched.arrFp j m.idx = false) :
    (d.cycle inp regs arrs).next.get m = (d.point j inp regs arrs).next.get m := by
  rw [cycle_eq_rest d inp regs arrs j]; exact Sched.runList_next_frame inp m _ _ h

/-! #### Last writer -/

theorem lastWriter_some {fp : Sched S → Nat → Bool} {i j : Nat} (h : d.lastWriter fp i = some j) :
    j < d.leaves.length ∧ fp (d.leaf j) i = true ∧ d.writesFrom fp (j + 1) i = false := by
  obtain ⟨hj, hp, hd⟩ := lastIdx_some _ _ _ h
  exact ⟨hj, by rw [leaf_of_lt d hj]; exact hp, hd⟩

theorem lastWriter_none {fp : Sched S → Nat → Bool} {i : Nat} (h : d.lastWriter fp i = none) :
    d.writesFrom fp 0 i = false := by
  simpa [writesFrom] using lastIdx_none _ _ h

/-- The cycle's register is what its last writer leaf leaves there. -/
theorem cycle_reg_last {j : Nat} {w : Nat} (m : Mem S.regs w)
    (h : d.lastWriter Sched.regFp m.idx = some j) :
    (d.cycle inp regs arrs).regs.get m = ((d.leaf j).run inp (d.point j inp regs arrs)).regs.get m := by
  rw [← point_succ]; exact cycle_reg_point d inp regs arrs _ m (d.lastWriter_some h).2.2

theorem cycle_wire_last {j : Nat} {w : Nat} (m : Mem S.wires w)
    (h : d.lastWriter Sched.wireFp m.idx = some j) :
    (d.cycle inp regs arrs).wires.get m = ((d.leaf j).run inp (d.point j inp regs arrs)).wires.get m := by
  rw [← point_succ]; exact cycle_wire_point d inp regs arrs _ m (d.lastWriter_some h).2.2

theorem cycle_next_last {j : Nat} {sh : ArrayShape} (m : Mem S.arrs sh)
    (h : d.lastWriter Sched.arrFp m.idx = some j) :
    (d.cycle inp regs arrs).next.get m = ((d.leaf j).run inp (d.point j inp regs arrs)).next.get m := by
  rw [← point_succ]; exact cycle_next_point d inp regs arrs _ m (d.lastWriter_some h).2.2

/-- A register no leaf writes keeps its start value. -/
theorem cycle_reg_none {w : Nat} (m : Mem S.regs w) (h : d.lastWriter Sched.regFp m.idx = none) :
    (d.cycle inp regs arrs).regs.get m = regs.get m :=
  cycle_reg_point d inp regs arrs 0 m (d.lastWriter_none h)

theorem cycle_wire_none {w : Nat} (m : Mem S.wires w) (h : d.lastWriter Sched.wireFp m.idx = none) :
    (d.cycle inp regs arrs).wires.get m = d.wireInit.get m :=
  cycle_wire_point d inp regs arrs 0 m (d.lastWriter_none h)

theorem cycle_next_none {sh : ArrayShape} (m : Mem S.arrs sh) (h : d.lastWriter Sched.arrFp m.idx = none) :
    (d.cycle inp regs arrs).next.get m = arrs.get m :=
  cycle_next_point d inp regs arrs 0 m (d.lastWriter_none h)

/-! #### Writer tables -/

/-- The first leaf writing `i`, if any. -/
def firstWriter (fp : Sched S → Nat → Bool) (i : Nat) : Option Nat :=
  firstIdx (fun L => fp L i) d.leaves

/-- First register writers and last wire writers, per position (checked once per design). -/
def regFirsts : List (Option Nat) := (List.range S.regs.length).map (d.firstWriter Sched.regFp)
def wireLasts : List (Option Nat) := (List.range S.wires.length).map (d.lastWriter Sched.wireFp)

theorem writesBefore_of_first {fp : Sched S → Nat → Bool} {k i : Nat}
    (h : (match d.firstWriter fp i with | none => true | some j => decide (k ≤ j)) = true) :
    d.writesBefore fp k i = false :=
  firstIdx_take _ _ _ h

theorem writesFrom_of_last {fp : Sched S → Nat → Bool} {j i : Nat}
    (h : (match d.lastWriter fp i with | none => true | some l => decide (l < j)) = true) :
    d.writesFrom fp j i = false := by
  cases hl : d.lastWriter fp i with
  | none => rw [hl] at h; have := d.lastWriter_none hl; simp only [writesFrom, List.drop_zero] at this ⊢
            exact List.any_eq_false.mpr fun L hL => List.any_eq_false.mp this L (List.mem_of_mem_drop hL)
  | some l =>
    rw [hl] at h
    have hlj : l < j := by simpa using h
    have := (d.lastWriter_some hl).2.2
    simp only [writesFrom] at this ⊢
    exact List.any_eq_false.mpr fun L hL => List.any_eq_false.mp this L
      (by rw [show j = (l + 1) + (j - (l + 1)) by omega, ← List.drop_drop] at hL
          exact List.mem_of_mem_drop hL)

/-! #### Expressions read at points -/

/-- No leaf in `[j, j+n)` writes a register or wire of `f`. -/
def quietIn (j n : Nat) (f : Fp) : Bool :=
  f.regs.all (fun i => !d.writesIn Sched.regFp j n i) && f.wires.all (fun i => !d.writesIn Sched.wireFp j n i)

theorem sameOn_point_mid (j n : Nat) (f : Fp) (h : d.quietIn j n f = true) :
    SameOn f (d.point j inp regs arrs) (d.point (j + n) inp regs arrs) := by
  simp only [quietIn, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  exact ⟨fun m hm => (point_reg_mid d inp regs arrs j n m (h.1 _ hm)).symm,
    fun m hm => (point_wire_mid d inp regs arrs j n m (h.2 _ hm)).symm,
    fun m _ => by simp only [point_arrs]⟩

/-- **Value congruence across points**: nothing in `[j, j+n)` writes what `e` reads. -/
theorem eval_point_congr (j n : Nat) {w : Nat} (e : Expr (Src S) w)
    (h : d.quietIn j n e.srcReads = true) :
    e.eval ((d.point j inp regs arrs).read inp) = e.eval ((d.point (j + n) inp regs arrs).read inp) :=
  Expr.eval_sameOn inp e (d.sameOn_point_mid inp regs arrs j n _ h)

/-- The state that reads the cycle-start registers and arrays and the given wires. -/
def _root_.XBlue.State.mix (regs : Env S.regs) (W : Env S.wires) (arrs : Arrays S.arrs) : State S :=
  ⟨regs, W, arrs, arrs⟩

/-- At point `j`, the registers of `f` are still the cycle-start ones and the
    wires of `f` already have their final values. -/
def stableAt (j : Nat) (f : Fp) : Bool :=
  f.regs.all (fun i => !d.writesBefore Sched.regFp j i) && f.wires.all (fun i => !d.writesFrom Sched.wireFp j i)

theorem sameOn_point_mix (j : Nat) (f : Fp) (h : d.stableAt j f = true) :
    SameOn f (d.point j inp regs arrs) (State.mix regs (d.cycle inp regs arrs).wires arrs) := by
  simp only [stableAt, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  exact ⟨fun m hm => point_reg_start d inp regs arrs j m (h.1 _ hm),
    fun m hm => (cycle_wire_point d inp regs arrs j m (h.2 _ hm)).symm,
    fun m _ => by simp only [point_arrs]; rfl⟩

/-- `stableAt` from the writer tables: only table lookups (and `f`) to evaluate. -/
def stableTbl (j : Nat) (f : Fp) (firstR lastW : List (Option Nat)) : Bool :=
  f.regs.all (fun i => match firstR[i]? with
    | some none => true | some (some k) => decide (j ≤ k) | none => false) &&
  f.wires.all (fun i => match lastW[i]? with
    | some none => true | some (some l) => decide (l < j) | none => false)

theorem lookup_map {f : Nat → Option Nat} {n i : Nat} {r : Option (Option Nat)}
    (h : ((List.range n).map f)[i]? = r) (hr : r ≠ none) : r = some (f i) := by
  by_cases hi : i < n
  · rw [← h, List.getElem?_map, List.getElem?_range hi]; rfl
  · rw [List.getElem?_map, List.getElem?_eq_none (by simp; omega)] at h
    exact absurd h.symm hr

theorem stableAt_of_tables {firstR lastW : List (Option Nat)} (hR : d.regFirsts = firstR)
    (hW : d.wireLasts = lastW) {j : Nat} {f : Fp} (h : stableTbl j f firstR lastW = true) :
    d.stableAt j f = true := by
  subst hR hW
  simp only [stableTbl, stableAt, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true] at h ⊢
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have hx := h.1 i hi
    generalize hr : (d.regFirsts)[i]? = r at hx
    have := lookup_map hr (by rintro rfl; simp at hx)
    subst this
    exact d.writesBefore_of_first (by cases hf : d.firstWriter Sched.regFp i <;> simp_all)
  · have hx := h.2 i hi
    generalize hr : (d.wireLasts)[i]? = r at hx
    have := lookup_map hr (by rintro rfl; simp at hx)
    subst this
    exact d.writesFrom_of_last (by cases hf : d.lastWriter Sched.wireFp i <;> simp_all)

def wireFirsts : List (Option Nat) := (List.range S.wires.length).map (d.firstWriter Sched.wireFp)

/-- `writesBefore` from a first-writer table. -/
theorem writesBefore_of_tbl {fp : Sched S → Nat → Bool} {n : Nat} {tbl : List (Option Nat)}
    (ht : (List.range n).map (d.firstWriter fp) = tbl) {k i : Nat}
    (h : (match tbl[i]? with | some none => true | some (some j) => decide (k ≤ j) | none => false) = true) :
    d.writesBefore fp k i = false := by
  subst ht
  generalize hr : ((List.range n).map (d.firstWriter fp))[i]? = r at h
  have := lookup_map hr (by rintro rfl; simp at h)
  subst this
  exact d.writesBefore_of_first (by cases hf : d.firstWriter fp i <;> simp_all)

/-- **Read at a point, in cycle terms**: `e` read at point `j` is `e` read on
    the cycle-start registers/arrays and the cycle's final wires. -/
theorem eval_point_mix (j : Nat) {w : Nat} (e : Expr (Src S) w) (h : d.stableAt j e.srcReads = true) :
    e.eval ((d.point j inp regs arrs).read inp) =
      e.eval ((State.mix regs (d.cycle inp regs arrs).wires arrs).read inp) :=
  Expr.eval_sameOn inp e (d.sameOn_point_mix inp regs arrs j _ h)

end Design

end XBlue
