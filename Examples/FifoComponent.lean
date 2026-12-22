-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

/-
  The two-entry FIFO as a `Component`, and a parent proved through it.

  `pipeline_implements` is the whole caller proof: the schedule's shape is the
  proof's shape. `pipeline_every_cycle` then holds for any enclosing design
  whose other rules stay outside the FIFO, at every cycle from reset.
-/
import XBlue.Core.Component
import Examples.FifoContract
namespace XBlue.Examples

variable {S : Sig} {w : Nat}

namespace Fifo2

variable (q : Fifo2 S w)

/-- The count (for the invariant) and the abstract queue. -/
def component : Component S (BitVec 2 × List (BitVec w)) where
  own := ⟨q.own, fun _ => false⟩
  view s := (s.regs.get q.cnt, q.abs s)
  view_congr s t h := by
    have hc := h.1 _ q.cnt (by simp [own])
    simp only [hc, q.abs_congr h.1]

/-- The count never reaches 3. -/
def CountOk (x : BitVec 2 × List (BitVec w)) : Prop := x.1 ≠ 3#2

/-- Enqueue appends when there is room. -/
def EnqStep (v : RExpr S w) : Step S (BitVec 2 × List (BitVec w)) := fun inp s a b =>
  b.2 = if a.2.length < 2 then a.2 ++ [v.eval (s.read inp)] else a.2

/-- Dequeue drops the head when there is one. -/
def DeqStep : Step S (BitVec 2 × List (BitVec w)) := fun _ _ a b =>
  b.2 = if a.2 ≠ [] then a.2.tail else a.2

private theorem step_of_guard {a : Action S} {inp : Env S.inps} {s : State S}
    (none : a.arrayWrites = []) (hg : a.guard.eval (s.read inp) = 1#1) :
    a.step inp s = writesIf true s inp a.writes s := by
  rw [Action.step_eq_arrayWritesIf, none]
  simp [Action.fires, hg, arrayWritesIf]

theorem enq_method (hq : q.WF) (v : RExpr S w) :
    q.component.Contract CountOk (q.enq v) (EnqStep v) := by
  intro inp s hinv
  have hok : q.Inv s := hinv
  have guard := q.enq_guard inp s hok
  by_cases room : (q.abs s).length < 2
  · have hg : (q.enq v).guard.eval (s.read inp) = 1#1 := guard.mpr room
    have h := q.enq_contract hq v inp s hok room
    rw [step_of_guard rfl hg]
    refine ⟨h.2, ?_⟩
    simp only [EnqStep, component, room, if_true]
    exact h.1
  · have hg : ¬ (q.enq v).guard.eval (s.read inp) = 1#1 := fun e => room (guard.mp e)
    rw [Action.step_not_fires (by simp [Action.fires, hg])]
    refine ⟨hinv, ?_⟩
    simp [EnqStep, component, room]

theorem deq_method (hq : q.WF) : q.component.Contract CountOk q.deq DeqStep := by
  intro inp s hinv
  have hok : q.Inv s := hinv
  have guard := q.deq_guard inp s hok
  by_cases some : q.abs s ≠ []
  · have hg : q.deq.guard.eval (s.read inp) = 1#1 := guard.mpr some
    have h := q.deq_contract hq inp s hok some
    rw [step_of_guard rfl hg]
    refine ⟨h.2, ?_⟩
    simp only [DeqStep, component, some, if_true, ne_eq, not_false_eq_true]
    exact h.1
  · have hg : ¬ q.deq.guard.eval (s.read inp) = 1#1 := fun e => some (guard.mp e)
    rw [Action.step_not_fires (by simp [Action.fires, hg])]
    refine ⟨hinv, ?_⟩
    simp [DeqStep, component, some]

/-- One cycle of `deq ≫ enq`, with arbitrary enables and data. -/
def PipelineStep (de ee : RExpr S 1) (v : RExpr S w) : Step S (BitVec 2 × List (BitVec w)) :=
  fun inp s a b => ∃ m,
    Step.guarded de DeqStep inp s a m ∧
    Step.guarded ee (EnqStep v) inp ((q.deq.when de).step inp s) m b

/-- **The caller's proof**: the schedule, read off through the contracts. -/
theorem pipeline_implements (hq : q.WF) (de ee : RExpr S 1) (v : RExpr S w) (rest : Sched S)
    (outside : rest.Outside q.component.own) :
    q.component.Implements CountOk
      (.rule "deq" (q.deq.when de) ≫ .rule "enq" ((q.enq v).when ee) ≫ rest)
      (q.PipelineStep de ee v) :=
  (((Component.Implements.rule ((q.deq_method hq).when de) "deq").seq
    (Component.Implements.rule ((q.enq_method hq v).when ee) "enq")).seq
    (Component.Implements.outside outside)).mono
    fun _ _ _ _ _ ⟨_, h, e⟩ => (e ▸ h)

/-- **Every cycle from reset**, in any parent whose other rules stay outside
    the FIFO. The parent's other state, array contents and inputs are arbitrary. -/
theorem pipeline_every_cycle (hq : q.WF) (de ee : RExpr S 1) (v : RExpr S w) (rest : Sched S)
    (outside : rest.Outside q.component.own) (d : Design S)
    (shape : d.sched = .rule "deq" (q.deq.when de) ≫ .rule "enq" ((q.enq v).when ee) ≫ rest)
    (arrs : Arrays S.arrs) (inputs : Nat → Env S.inps)
    (resetCount : d.reset.get q.cnt ≠ 3#2) (n : Nat) :
    q.PipelineStep de ee v (inputs (n + 1))
      (d.start (d.trace arrs inputs n).regs (d.trace arrs inputs n).next)
      (q.component.view (d.trace arrs inputs n)) (q.component.view (d.trace arrs inputs (n + 1))) :=
  Component.trace_step (shape ▸ q.pipeline_implements hq de ee v rest outside) arrs inputs
    resetCount n

end Fifo2

/-- The hypotheses are satisfiable: a concrete 8-bit FIFO whose enables and data
    come straight from its inputs, with nothing else in the design. -/
theorem pipeline_instance (inputs : Nat → Env (FS 8).inps) (n : Nat) :
    let de : RExpr (FS 8) 1 := inp (.there (.there .here))
    let ee : RExpr (FS 8) 1 := inp .here
    let v : RExpr (FS 8) 8 := inp (.there .here)
    let d := fifoDesign 8 (.rule "deq" ((q 8).deq.when de) ≫ .rule "enq" (((q 8).enq v).when ee) ≫ .skip)
    (q 8).PipelineStep de ee v (inputs (n + 1))
      (d.start (d.trace .nil inputs n).regs (d.trace .nil inputs n).next)
      ((q 8).component.view (d.trace .nil inputs n))
      ((q 8).component.view (d.trace .nil inputs (n + 1))) :=
  (q 8).pipeline_every_cycle ⟨by decide, by decide, by decide⟩ _ _ _ .skip
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _ rfl .nil inputs (by decide) n

end XBlue.Examples
