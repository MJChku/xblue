-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

/-
  XBlue.Interface — reasoning through a module's interface.

  A module instance owns some register positions (`own`). Its methods are
  actions whose writes stay inside `own`; everything else in the enclosing
  design stays outside. Then:

    * `writesIf_outside` — writes outside `own` leave the instance unchanged;
    * `step_both_left` / `step_both_right` — inside a rule that calls a
      method (on either side of `Action.both`), the instance ends up exactly
      as if the method's writes ran alone.

  So a method contract is proved once, about the method's own writes, and
  holds at every call site. Callers never unfold the method.
-/
import XBlue.Reasoning.Frame
namespace XBlue

variable {S : Sig}

/-- Two states agree on the registers at positions satisfying `own`. -/
def Agree (own : Nat → Bool) (s s' : State S) : Prop :=
  ∀ w (m : Mem S.regs w), own m.idx → s.regs.get m = s'.regs.get m

/-- A write that touches no owned register. -/
def Write.Outside (own : Nat → Bool) (wr : Write S) : Prop :=
  ∀ i, own i → wr.writesReg i = false

/-- A write that touches only owned registers (and no wires). -/
def Write.Inside (own : Nat → Bool) (wr : Write S) : Prop :=
  match wr.dst with
  | .reg m => own m.idx
  | .wire _ => False

namespace Agree

variable {own : Nat → Bool}

theorem refl (s : State S) : Agree own s s := fun _ _ _ => rfl

theorem symm {s s' : State S} (h : Agree own s s') : Agree own s' s :=
  fun w m hm => (h w m hm).symm

theorem trans {s s' s'' : State S} (h : Agree own s s') (h' : Agree own s' s'') :
    Agree own s s'' :=
  fun w m hm => (h w m hm).trans (h' w m hm)

end Agree

theorem Mem.eq_of_idx {ι : Type} {ws : List ι} {w w' : ι} (m : Mem ws w) (m' : Mem ws w')
    (h : m.idx = m'.idx) : w = w' ∧ HEq m m' := by
  induction m with
  | here => cases m' with
    | here => exact ⟨rfl, HEq.rfl⟩
    | there _ => simp [Mem.idx] at h
  | there m ih => cases m' with
    | here => simp [Mem.idx] at h
    | there m' =>
      obtain ⟨rfl, he⟩ := ih m' (by simpa [Mem.idx] using h)
      cases he
      exact ⟨rfl, HEq.rfl⟩

/-- Writes that avoid the owned registers leave them unchanged. -/
theorem writesIf_outside (own : Nat → Bool) (c : Bool) (pre : State S) (inp : Env S.inps)
    (ws : List (Write S)) (t : State S) (h : ∀ wr ∈ ws, wr.Outside own) :
    Agree own (writesIf c pre inp ws t) t :=
  fun _ m hm => writesIf_reg_frame c pre inp m ws t (fun wr hwr => h wr hwr _ hm)

/-- One write preserves agreement on owned registers, provided an owned
    destination receives the same value on both sides. -/
theorem Agree.write {own : Nat → Bool} {t t' : State S} (h : Agree own t t') {w : Nat}
    (d : Dst S w) (v v' : BitVec w)
    (hv : ∀ m : Mem S.regs w, d = .reg m → own m.idx → v = v') :
    Agree own (t.write d v) (t'.write d v') := by
  intro u m hm
  cases d with
  | wire _ => exact h u m hm
  | reg m' =>
    simp only [State.write]
    by_cases hi : m'.idx = m.idx
    · obtain ⟨rfl, he⟩ := Mem.eq_of_idx m' m hi
      cases he
      simp [hv m' rfl hm]
    · rw [HList.get_set_ne _ _ _ _ hi, HList.get_set_ne _ _ _ _ hi]
      exact h u m hm

/-- The owned outcome of a list of writes depends only on the owned part of
    the state it is applied to. -/
theorem writesIf_agree (own : Nat → Bool) (c : Bool) (pre : State S) (inp : Env S.inps) :
    ∀ (ws : List (Write S)) (t t' : State S), Agree own t t' →
      Agree own (writesIf c pre inp ws t) (writesIf c pre inp ws t')
  | [], _, _, h => h
  | wr :: ws, t, t', h => by
    simp only [writesIf]
    refine writesIf_agree own c pre inp ws _ _ (h.write wr.dst _ _ ?_)
    intro m hd hm
    cases c with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, if_false, hd, State.cur]
      exact h _ m hm

theorem writesIf_append (c : Bool) (pre : State S) (inp : Env S.inps)
    (ws ws' : List (Write S)) (t : State S) :
    writesIf c pre inp (ws ++ ws') t = writesIf c pre inp ws' (writesIf c pre inp ws t) := by
  induction ws generalizing t with
  | nil => rfl
  | cons wr ws ih => exact ih _

/-- **A method called on the left of `both`**: the instance ends up as if
    only the method's writes ran (with the combined rule's firing). -/
theorem step_both_left (own : Nat → Bool) (a b : Action S) (inp : Env S.inps) (s : State S)
    (hb : ∀ wr ∈ b.writes, wr.Outside own) :
    Agree own ((a.both b).step inp s) (writesIf ((a.both b).fires inp s) s inp a.writes s) := by
  simp only [Action.step, Action.both, writesIf_append]
  exact writesIf_outside own _ s inp b.writes _ hb

/-- **A method called on the right of `both`.** -/
theorem step_both_right (own : Nat → Bool) (a b : Action S) (inp : Env S.inps) (s : State S)
    (hb : ∀ wr ∈ b.writes, wr.Outside own) :
    Agree own ((b.both a).step inp s) (writesIf ((b.both a).fires inp s) s inp a.writes s) := by
  simp only [Action.step, Action.both, writesIf_append]
  exact writesIf_agree own _ s inp a.writes _ _ (writesIf_outside own _ s inp b.writes _ hb)

/-- A rule that calls no method of the instance leaves it unchanged. -/
theorem step_outside (own : Nat → Bool) (a : Action S) (inp : Env S.inps) (s : State S)
    (ha : ∀ wr ∈ a.writes, wr.Outside own) : Agree own (a.step inp s) s :=
  writesIf_outside own _ s inp a.writes s ha

end XBlue
