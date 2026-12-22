-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

/-
  The two-entry FIFO's interface contract, proved once for an instance placed
  anywhere in any design, and a caller proved from the contract alone.

  `enq_contract` / `deq_contract` speak only about the abstract queue `abs`
  and the instance's own writes. `pipeline_queue` then shows what a parent
  schedule `deq ≫ enq` does to the queue without unfolding the FIFO: it uses
  the contracts plus the interface lemmas of `XBlue.Interface`.
-/
import XBlue.Reasoning.Interface
import Examples.Fifo
namespace XBlue.Examples

variable {S : Sig} {w : Nat}

namespace Fifo2

variable (q : Fifo2 S w)

/-- The instance's registers are three distinct positions. -/
structure WF : Prop where
  d0_d1 : q.d0.idx ≠ q.d1.idx
  d0_cnt : q.d0.idx ≠ q.cnt.idx
  d1_cnt : q.d1.idx ≠ q.cnt.idx

/-- The register positions the instance owns. -/
def own (i : Nat) : Bool := i == q.d0.idx || i == q.d1.idx || i == q.cnt.idx

/-- The abstract queue held by the instance. -/
def abs (s : State S) : List (BitVec w) :=
  let c := s.regs.get q.cnt
  if c = 0#2 then [] else if c = 1#2 then [s.regs.get q.d0] else [s.regs.get q.d0, s.regs.get q.d1]

/-- The count never reaches 3. -/
def Inv (s : State S) : Prop := s.regs.get q.cnt ≠ 3#2

theorem abs_congr {s s' : State S} (h : Agree q.own s s') : q.abs s = q.abs s' := by
  simp only [abs]
  rw [h _ q.cnt (by simp [own]), h _ q.d0 (by simp [own]), h _ q.d1 (by simp [own])]

theorem inv_congr {s s' : State S} (h : Agree q.own s s') : q.Inv s ↔ q.Inv s' := by
  simp only [Inv]; rw [h _ q.cnt (by simp [own])]

/-- **Enqueue contract.** If the enqueue's writes run with the rule firing,
    the queue gains `x` (read in the rule's starting state). -/
theorem enq_contract (hq : q.WF) (x : RExpr S w) (inp : Env S.inps) (s : State S)
    (hinv : q.Inv s) (hready : (q.abs s).length < 2) :
    let t := writesIf true s inp (q.enq x).writes s
    q.abs t = q.abs s ++ [x.eval (s.read inp)] ∧ q.Inv t := by
  have h01 := hq.d0_d1; have h0c := hq.d0_cnt; have h1c := hq.d1_cnt
  simp only [Inv] at hinv
  simp only [abs, Inv, enq, setR, rd, writesIf, State.write, State.read, if_true,
    Expr.eval, Expr.cmpVal, Expr.binVal, HList.get_set_same,
    HList.get_set_ne _ _ _ _ h0c.symm, HList.get_set_ne _ _ _ _ h1c.symm,
    HList.get_set_ne _ _ _ _ h01.symm]
  simp only [abs] at hready
  have cases3 : ∀ c : BitVec 2, c ≠ 3#2 → c = 0#2 ∨ c = 1#2 ∨ c = 2#2 := by decide
  rcases cases3 _ hinv with hc | hc | hc <;> simp [hc] at hready ⊢

theorem enq_guard (inp : Env S.inps) (s : State S) (hinv : q.Inv s) :
    q.notFull.eval (s.read inp) = 1#1 ↔ (q.abs s).length < 2 := by
  simp only [Inv] at hinv
  simp only [notFull, abs, rd, Expr.eval, Expr.cmpVal, State.read]
  have cases3 : ∀ c : BitVec 2, c ≠ 3#2 → c = 0#2 ∨ c = 1#2 ∨ c = 2#2 := by decide
  rcases cases3 _ hinv with hc | hc | hc <;> simp [hc]

/-- **Dequeue contract.** If the dequeue's writes run with the rule firing,
    the queue loses its head. -/
theorem deq_contract (hq : q.WF) (inp : Env S.inps) (s : State S)
    (hinv : q.Inv s) (hne : q.abs s ≠ []) :
    let t := writesIf true s inp q.deq.writes s
    q.abs t = (q.abs s).tail ∧ q.Inv t := by
  have h01 := hq.d0_d1; have h0c := hq.d0_cnt; have h1c := hq.d1_cnt
  simp only [Inv] at hinv
  simp only [abs, Inv, deq, setR, rd, writesIf, State.write, State.read, if_true,
    Expr.eval, Expr.binVal, HList.get_set_same,
    HList.get_set_ne _ _ _ _ h0c.symm, HList.get_set_ne _ _ _ _ h1c.symm]
  simp only [abs] at hne
  have cases3 : ∀ c : BitVec 2, c ≠ 3#2 → c = 0#2 ∨ c = 1#2 ∨ c = 2#2 := by decide
  rcases cases3 _ hinv with hc | hc | hc <;> simp [hc] at hne ⊢

theorem deq_guard (inp : Env S.inps) (s : State S) (hinv : q.Inv s) :
    q.notEmpty.eval (s.read inp) = 1#1 ↔ q.abs s ≠ [] := by
  simp only [Inv] at hinv
  simp only [notEmpty, abs, rd, Expr.eval, Expr.cmpVal, State.read]
  have cases3 : ∀ c : BitVec 2, c ≠ 3#2 → c = 0#2 ∨ c = 1#2 ∨ c = 2#2 := by decide
  rcases cases3 _ hinv with hc | hc | hc <;> simp [hc]

theorem first_value (inp : Env S.inps) (s : State S) (hne : q.abs s ≠ []) :
    q.first.eval (s.read inp) = (q.abs s).headD 0 := by
  simp only [abs] at hne ⊢
  split_ifs at hne ⊢ <;> simp_all [first, rd, Expr.eval, State.read]

end Fifo2

/-- A rule `a.when c` runs `a`'s writes exactly when `c` and `a`'s guard hold. -/
theorem when_step (c : RExpr S 1) (a : Action S) (inp : Env S.inps) (s : State S) :
    (a.when c).step inp s =
      if c.eval (s.read inp) = 1#1 ∧ a.guard.eval (s.read inp) = 1#1
      then arrayWritesIf true s inp a.arrayWrites (writesIf true s inp a.writes s) else s := by
  have and1 : ∀ x y : BitVec 1, (x &&& y = 1#1) = (x = 1#1 ∧ y = 1#1) := by decide
  simp only [Action.step_eq_arrayWritesIf, Action.fires, Action.when, Expr.eval, Expr.binVal, and1]
  split_ifs with h <;> simp [h, writesIf_false]

/-- **A caller, proved through the interface.** Any parent that dequeues and
    then enqueues one FIFO instance, under arbitrary enable conditions and
    data, implements the pipeline-queue specification on that instance. The
    proof uses only the contracts above; it never unfolds the FIFO. -/
theorem pipeline_queue (q : Fifo2 S w) (hq : q.WF) (deqEn enqEn : RExpr S 1) (x : RExpr S w)
    (inp : Env S.inps) (s : State S) (hinv : q.Inv s) :
    let s1 := (q.deq.when deqEn).step inp s
    let s2 := ((q.enq x).when enqEn).step inp s1
    q.abs s2 = (pipelineSpec (q.abs s) (decide (enqEn.eval (s1.read inp) = 1#1))
        (decide (deqEn.eval (s.read inp) = 1#1)) (x.eval (s1.read inp))).queue ∧ q.Inv s2 := by
  intro s1 s2
  -- First rule: dequeue.
  have h1 : q.abs s1 = (if deqEn.eval (s.read inp) = 1#1 ∧ q.abs s ≠ [] then (q.abs s).tail
      else q.abs s) ∧ q.Inv s1 := by
    simp only [s1, when_step, show q.deq.guard = q.notEmpty from rfl, q.deq_guard inp s hinv]
    split_ifs with hd
    · exact q.deq_contract hq inp s hinv hd.2
    · exact ⟨rfl, hinv⟩
  -- Second rule: enqueue, on the state the first rule produced.
  have h2 : q.abs s2 = (if enqEn.eval (s1.read inp) = 1#1 ∧ (q.abs s1).length < 2
      then q.abs s1 ++ [x.eval (s1.read inp)] else q.abs s1) ∧ q.Inv s2 := by
    simp only [s2, when_step, show (q.enq x).guard = q.notFull from rfl, q.enq_guard inp s1 h1.2]
    split_ifs with he
    · exact q.enq_contract hq x inp s1 h1.2 he.2
    · exact ⟨rfl, h1.2⟩
  refine ⟨?_, h2.2⟩
  rw [h2.1, h1.1]
  simp only [pipelineSpec]
  by_cases hd : deqEn.eval (s.read inp) = 1#1 <;> by_cases hne : q.abs s = [] <;>
    simp [hd, hne, List.isEmpty_iff]

end XBlue.Examples
