-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

/-
  A two-entry FIFO, written once. Its methods are guarded atomic actions.
  The *caller's* schedule decides whether it behaves as a pipeline FIFO
  (`deq ≫ enq`: enqueue may use the slot freed this cycle) or a bypass FIFO
  (`enq ≫ deq`: dequeue may return the value enqueued this cycle). There is
  no EHR and no second FIFO module.
-/
import XBlue.Lower.Netlist
namespace XBlue.Examples

variable {S : Sig}

/-- Shorthands for rule-level expressions and writes. -/
def rd {w : Nat} (m : Mem S.regs w) : RExpr S w := .var (.reg m)
def inp {w : Nat} (m : Mem S.inps w) : RExpr S w := .var (.inp m)
def setR {w : Nat} (m : Mem S.regs w) (e : RExpr S w) : Write S := ⟨w, .reg m, e⟩
def setW {w : Nat} (m : Mem S.wires w) (e : RExpr S w) : Write S := ⟨w, .wire m, e⟩

/-- A FIFO instance: where its three registers live in the enclosing design. -/
structure Fifo2 (S : Sig) (w : Nat) where
  d0 : Mem S.regs w
  d1 : Mem S.regs w
  cnt : Mem S.regs 2

namespace Fifo2

variable {w : Nat} (q : Fifo2 S w)

def notFull : RExpr S 1 := .cmp .ult (rd q.cnt) (.const 2#2)
def notEmpty : RExpr S 1 := .cmp .ne (rd q.cnt) (.const 0#2)

def enq (x : RExpr S w) : Action S where
  guard := q.notFull
  writes := [setR q.d0 (.mux (.cmp .eq (rd q.cnt) (.const 0#2)) x (rd q.d0)),
             setR q.d1 (.mux (.cmp .eq (rd q.cnt) (.const 1#2)) x (rd q.d1)),
             setR q.cnt (.binop .add (rd q.cnt) (.const 1#2))]

def first : RExpr S w := rd q.d0

def deq : Action S where
  guard := q.notEmpty
  writes := [setR q.d0 (rd q.d1), setR q.cnt (.binop .sub (rd q.cnt) (.const 1#2))]

end Fifo2

/-- Export a method at the top level: `rdy` reports its guard, and it fires
    when the environment raises `en`. Both happen at this point of the chain. -/
def export_ (name : String) (en : Mem S.inps 1) (rdy : Mem S.wires 1) (a : Action S) : Sched S :=
  .rule (name ++ "_rdy") { writes := [setW rdy a.guard] } ≫ .rule name (a.when (inp en))

/-! ### The top-level design: one FIFO, two exported methods. -/

/-- Registers d0, d1, cnt; wires deq_data, enq_rdy, deq_rdy; inputs
    enq_en, enq_data, deq_en. -/
abbrev FS (w : Nat) : Sig := { regs := [w, w, 2], wires := [w, 1, 1], inps := [1, w, 1] }

def q (w : Nat) : Fifo2 (FS w) w := ⟨.here, .there .here, .there (.there .here)⟩

def enqTop (w : Nat) : Sched (FS w) :=
  export_ "enq" .here (.there .here) ((q w).enq (inp (.there .here)))

def deqTop (w : Nat) : Sched (FS w) :=
  export_ "deq" (.there (.there .here)) (.there (.there .here))
    { (q w).deq with writes := setW .here (q w).first :: (q w).deq.writes }

def fifoDesign (w : Nat) (sched : Sched (FS w)) : Design (FS w) where
  regNames := .cons "d0" (.cons "d1" (.cons "cnt" .nil))
  wireNames := .cons "deq_data" (.cons "enq_rdy" (.cons "deq_rdy" .nil))
  inpNames := .cons "enq_en" (.cons "enq_data" (.cons "deq_en" .nil))
  outputs := [⟨w, .here⟩, ⟨1, .there .here⟩, ⟨1, .there (.there .here)⟩]
  reset := .cons 0 (.cons 0 (.cons 0 .nil))
  wireInit := .cons 0 (.cons 0 (.cons 0 .nil))
  sched := sched

/-- Pipeline FIFO: dequeue first, so a full FIFO can accept while draining. -/
def pipelineFifo (w : Nat) := fifoDesign w (deqTop w ≫ enqTop w)
/-- Bypass FIFO: enqueue first, so an empty FIFO can pass a value through. -/
def bypassFifo (w : Nat) := fifoDesign w (enqTop w ≫ deqTop w)

/-! ### Specification: an abstract queue of at most two elements. -/

def abs {w : Nat} (regs : Env (FS w).regs) : List (BitVec w) :=
  match regs with
  | .cons d0 (.cons d1 (.cons c .nil)) =>
    if c = 0#2 then [] else if c = 1#2 then [d0] else [d0, d1]

def Inv {w : Nat} (regs : Env (FS w).regs) : Prop :=
  match regs with
  | .cons _ (.cons _ (.cons c .nil)) => c ≠ 3#2

structure Obs (w : Nat) where
  queue : List (BitVec w)
  deqData : BitVec w
  enqRdy : Bool
  deqRdy : Bool
  deriving DecidableEq

/-- What a pipeline FIFO must do in one cycle. -/
def pipelineSpec {w : Nat} (qs : List (BitVec w)) (enqEn deqEn : Bool) (x : BitVec w) : Obs w :=
  let deqRdy := !qs.isEmpty
  let deqFire := deqEn && deqRdy
  let q1 := if deqFire then qs.tail else qs
  let enqRdy := decide (q1.length < 2)
  { queue := if enqEn && enqRdy then q1 ++ [x] else q1,
    deqData := if deqFire then qs.headD 0 else 0, enqRdy, deqRdy }

def observe {w : Nat} (s : State (FS w)) : Obs w :=
  match s.wires with
  | .cons dd (.cons er (.cons dr .nil)) =>
    { queue := abs s.regs, deqData := dd, enqRdy := er = 1#1, deqRdy := dr = 1#1 }

theorem pipeline_correct {w : Nat} (regs : Env (FS w).regs) (hinv : Inv regs)
    (enqEn : BitVec 1) (x : BitVec w) (deqEn : BitVec 1) :
    let s := (pipelineFifo w).cycle (.cons enqEn (.cons x (.cons deqEn .nil))) regs
    observe s = pipelineSpec (abs regs) (enqEn = 1#1) (deqEn = 1#1) x ∧ Inv s.regs := by
  match regs, hinv with
  | .cons d0 (.cons d1 (.cons c .nil)), hinv =>
    simp only [Inv] at hinv
    have hc : c = 0#2 ∨ c = 1#2 ∨ c = 2#2 := by revert c; decide
    have he : enqEn = 0#1 ∨ enqEn = 1#1 := by revert enqEn; decide
    have hd : deqEn = 0#1 ∨ deqEn = 1#1 := by revert deqEn; decide
    rcases hc with rfl | rfl | rfl <;> rcases he with rfl | rfl <;> rcases hd with rfl | rfl <;>
      simp [pipelineFifo, fifoDesign, Design.cycle, deqTop, enqTop, export_, Sched.run,
        Action.step, Action.fires, Action.when, Fifo2.enq, Fifo2.deq, Fifo2.first,
        Fifo2.notFull, Fifo2.notEmpty, q, writesIf, State.write, State.cur, State.read,
        HList.set, HList.get, Expr.eval, Expr.binVal, Expr.cmpVal, rd, inp, setR, setW, observe, abs, Inv,
        pipelineSpec]

/-- What a bypass FIFO must do in one cycle. -/
def bypassSpec {w : Nat} (qs : List (BitVec w)) (enqEn deqEn : Bool) (x : BitVec w) : Obs w :=
  let enqRdy := decide (qs.length < 2)
  let q1 := if enqEn && enqRdy then qs ++ [x] else qs
  let deqRdy := !q1.isEmpty
  let deqFire := deqEn && deqRdy
  { queue := if deqFire then q1.tail else q1,
    deqData := if deqFire then q1.headD 0 else 0, enqRdy, deqRdy }

theorem bypass_correct {w : Nat} (regs : Env (FS w).regs) (hinv : Inv regs)
    (enqEn : BitVec 1) (x : BitVec w) (deqEn : BitVec 1) :
    let s := (bypassFifo w).cycle (.cons enqEn (.cons x (.cons deqEn .nil))) regs
    observe s = bypassSpec (abs regs) (enqEn = 1#1) (deqEn = 1#1) x ∧ Inv s.regs := by
  match regs, hinv with
  | .cons d0 (.cons d1 (.cons c .nil)), hinv =>
    simp only [Inv] at hinv
    have hc : c = 0#2 ∨ c = 1#2 ∨ c = 2#2 := by revert c; decide
    have he : enqEn = 0#1 ∨ enqEn = 1#1 := by revert enqEn; decide
    have hd : deqEn = 0#1 ∨ deqEn = 1#1 := by revert deqEn; decide
    rcases hc with rfl | rfl | rfl <;> rcases he with rfl | rfl <;> rcases hd with rfl | rfl <;>
      simp [bypassFifo, fifoDesign, Design.cycle, deqTop, enqTop, export_, Sched.run,
        Action.step, Action.fires, Action.when, Fifo2.enq, Fifo2.deq, Fifo2.first,
        Fifo2.notFull, Fifo2.notEmpty, q, writesIf, State.write, State.cur, State.read,
        HList.set, HList.get, Expr.eval, Expr.binVal, Expr.cmpVal, rd, inp, setR, setW, observe, abs, Inv,
        bypassSpec]

end XBlue.Examples
