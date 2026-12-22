-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

/-
  XBlue.Frame — what a rule does not write, it does not change.

  This is what lets a method's contract be proved once, against the method's
  own registers, and reused in any parent that calls it: the parent's other
  writes cannot touch the instance's state unless they name its registers.
-/
import XBlue.Core.Rule
namespace XBlue

variable {S : Sig}

/-- Does this write target register position `i`? -/
def Write.writesReg (wr : Write S) (i : Nat) : Bool :=
  match wr.dst with
  | .reg m => m.idx == i
  | .wire _ => false

theorem writesIf_reg_frame (c : Bool) (pre : State S) (inp : Env S.inps) {w : Nat}
    (m : Mem S.regs w) :
    ∀ (ws : List (Write S)) (t : State S), (∀ wr ∈ ws, wr.writesReg m.idx = false) →
      (writesIf c pre inp ws t).regs.get m = t.regs.get m
  | [], _, _ => rfl
  | wr :: ws, t, h => by
    simp only [writesIf]
    rw [writesIf_reg_frame c pre inp m ws _ (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    have hw := h wr List.mem_cons_self
    rcases wr with ⟨_, d, _⟩
    cases d with
    | reg m' =>
      simp only [Write.writesReg, beq_eq_false_iff_ne] at hw
      exact HList.get_set_ne _ _ _ _ hw
    | wire _ => rfl

/-- **Frame rule for actions**: an action changes no register it does not
    write, whether or not it fires. -/
theorem Action.step_reg_frame (a : Action S) (inp : Env S.inps) (s : State S) {w : Nat}
    (m : Mem S.regs w) (h : ∀ wr ∈ a.writes, wr.writesReg m.idx = false) :
    (a.step inp s).regs.get m = s.regs.get m := by
  simp only [Action.step]
  exact writesIf_reg_frame _ _ _ m _ _ h

end XBlue
