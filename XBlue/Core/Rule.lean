-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

/-
  XBlue.Rule — rules, actions, and explicit schedules.

  A module has registers (persist across cycles; a write is visible to later
  rules), wires (start each cycle at a fixed default; carry values forward
  within the cycle), inputs, and synchronous arrays, collected in a `Sig`.
  Array reads always observe start-of-cycle contents. Ordered, optionally
  byte-masked write ports update arrays at the edge; later rules do not read
  those pending writes.

  A rule is an atomic action: a guard and a list of writes, all reading the
  state the rule starts from. If the guard is false the rule does nothing.
  There is no scheduler: the cycle is the schedule written by the designer.

    a ≫ b  — b runs on the state a produced (a combinational path)
    a ∥ b  — a and b both read the state before them; they must write
             disjoint registers, wires, and arrays (`Sched.WF`)

  Methods of submodules are ordinary Lean functions producing `Action`s;
  calling one inlines it, conjoining its guard with the caller's.
-/
import XBlue.Core.Expr
import XBlue.Core.Array

namespace XBlue

/-- Register, wire and input widths, plus (address width, word width) arrays. -/
structure Sig where
  regs : List Nat
  wires : List Nat
  inps : List Nat
  arrs : List ArrayShape := []

abbrev Sig.arrWidths (S : Sig) := S.arrs.map arrayWidth

variable {S : Sig}

/-- What a rule may read. -/
inductive Src (S : Sig) : Nat → Type where
  | reg {w : Nat} : Mem S.regs w → Src S w
  | wire {w : Nat} : Mem S.wires w → Src S w
  | inp {w : Nat} : Mem S.inps w → Src S w
  | arr {shape : ArrayShape} : Mem S.arrs shape → Src S (arrayWidth shape)

/-- Rule-level expression. -/
abbrev RExpr (S : Sig) := Expr (Src S)

/-- Read an array without asking elaboration to invert its packed width. -/
def RExpr.readArray {shape : ArrayShape} (m : Mem S.arrs shape)
    (index : RExpr S shape.1) : RExpr S shape.2 := .aread (mw := arrayWidth shape) (.arr m) index

/-- What a rule may write. -/
inductive Dst (S : Sig) (w : Nat) : Type where
  | reg : Mem S.regs w → Dst S w
  | wire : Mem S.wires w → Dst S w

structure Write (S : Sig) where
  w : Nat
  dst : Dst S w
  val : RExpr S w

/-- An ordered synchronous write port. All expressions read the rule prestate.
    Each mask bit selects `shape.granule` consecutive bits, starting at the LSB;
    a final partial lane is supported. `none` writes the full word. -/
structure ArrayWrite (S : Sig) where
  shape : ArrayShape
  dst : Mem S.arrs shape
  en : RExpr S 1 := .const 1#1
  idx : RExpr S shape.1
  data : RExpr S shape.2
  mask : Option (RExpr S (Memory.maskWidth shape.2 shape.granule)) := none

/-- An atomic action: all writes happen iff `guard` is true. -/
structure Action (S : Sig) where
  guard : RExpr S 1 := .const 1#1
  writes : List (Write S) := []
  arrayWrites : List (ArrayWrite S) := []

namespace Action

/-- Parallel composition inside one rule: both or neither. -/
def both (a b : Action S) : Action S :=
  ⟨.binop .and a.guard b.guard, a.writes ++ b.writes, a.arrayWrites ++ b.arrayWrites⟩

/-- Add an explicit condition to an action. -/
def when (c : RExpr S 1) (a : Action S) : Action S :=
  ⟨.binop .and c a.guard, a.writes, a.arrayWrites⟩

end Action

inductive Sched (S : Sig) where
  | skip : Sched S
  | rule (name : String) (a : Action S) : Sched S
  | seq : Sched S → Sched S → Sched S
  | par : Sched S → Sched S → Sched S

/-- Chain: the right schedule sees the left one's writes. -/
infixl:60 " ≫ " => Sched.seq
/-- Parallel: both sides read the same starting state. -/
infixl:65 " ∥ " => Sched.par

structure State (S : Sig) where
  regs : Env S.regs
  wires : Env S.wires
  arrs : Arrays S.arrs := Arrays.zero S.arrs
  next : Arrays S.arrs := arrs

namespace State

def read (s : State S) (inp : Env S.inps) : ∀ w, Src S w → BitVec w
  | _, .reg m => s.regs.get m
  | _, .wire m => s.wires.get m
  | _, .inp m => inp.get m
  | _, .arr m => s.arrs.get m

def cur (s : State S) {w : Nat} : Dst S w → BitVec w
  | .reg m => s.regs.get m
  | .wire m => s.wires.get m

def write (s : State S) {w : Nat} : Dst S w → BitVec w → State S
  | .reg m, v => { s with regs := s.regs.set m v }
  | .wire m, v => { s with wires := s.wires.set m v }

/-- Merge disjoint parallel results, including pending array writes. -/
def select (pr pw pa : Nat → Bool) (a b : State S) : State S :=
  ⟨HList.select pr a.regs b.regs, HList.select pw a.wires b.wires, a.arrs,
    HList.select pa a.next b.next⟩

theorem write_cur (s : State S) {w : Nat} (d : Dst S w) : s.write d (s.cur d) = s := by
  cases d <;> simp [write, cur, HList.set_get_self]

end State

/-- Apply writes evaluated in `pre`, each guarded by `c`. With `c = false`
    every write rewrites the current value, so the state is unchanged. -/
def writesIf (c : Bool) (pre : State S) (inp : Env S.inps) :
    List (Write S) → State S → State S
  | [], t => t
  | wr :: ws, t =>
    writesIf c pre inp ws (t.write wr.dst (if c then wr.val.eval (pre.read inp) else t.cur wr.dst))

theorem writesIf_false (pre : State S) (inp : Env S.inps) (ws : List (Write S)) (t : State S) :
    writesIf false pre inp ws t = t := by
  induction ws generalizing t with
  | nil => rfl
  | cons wr ws ih => simp [writesIf, State.write_cur, ih]

/-- Evaluate one write port against the rule prestate and apply it at the edge. -/
def ArrayWrite.apply (wr : ArrayWrite S) (c : Bool) (pre : State S)
    (inp : Env S.inps) (t : State S) : State S :=
  { t with next := (t.next.set wr.dst
      (Memory.maskedLaneWriteVal wr.shape.granule (t.next.get wr.dst)
        (if c then wr.en.eval (pre.read inp) else 0) (wr.idx.eval (pre.read inp))
        (wr.data.eval (pre.read inp)) (wr.mask.map (fun e => e.eval (pre.read inp))))) }

def arrayWritesIf (c : Bool) (pre : State S) (inp : Env S.inps) :
    List (ArrayWrite S) → State S → State S
  | [], t => t
  | wr :: ws, t => arrayWritesIf c pre inp ws (wr.apply c pre inp t)

@[simp] theorem arrayWritesIf_false (pre : State S) (inp : Env S.inps)
    (ws : List (ArrayWrite S)) (t : State S) : arrayWritesIf false pre inp ws t = t := by
  induction ws generalizing t with
  | nil => rfl
  | cons wr ws ih =>
    simp only [arrayWritesIf, ArrayWrite.apply, Bool.false_eq_true, ↓reduceIte, ih]
    rw [Memory.maskedLaneWriteVal_zero (aw := wr.shape.1) (dw := wr.shape.2) wr.shape.granule, HList.set_get_self]

@[simp] theorem arrayWritesIf_regs (c : Bool) (pre : State S) (inp : Env S.inps)
    (ws : List (ArrayWrite S)) (t : State S) : (arrayWritesIf c pre inp ws t).regs = t.regs := by
  induction ws generalizing t with
  | nil => rfl
  | cons wr ws ih => exact ih _

@[simp] theorem arrayWritesIf_wires (c : Bool) (pre : State S) (inp : Env S.inps)
    (ws : List (ArrayWrite S)) (t : State S) : (arrayWritesIf c pre inp ws t).wires = t.wires := by
  induction ws generalizing t with
  | nil => rfl
  | cons wr ws ih => exact ih _

@[simp] theorem arrayWritesIf_arrs (c : Bool) (pre : State S) (inp : Env S.inps)
    (ws : List (ArrayWrite S)) (t : State S) : (arrayWritesIf c pre inp ws t).arrs = t.arrs := by
  induction ws generalizing t with
  | nil => rfl
  | cons wr ws ih => exact ih _

namespace Action

def fires (a : Action S) (inp : Env S.inps) (s : State S) : Bool :=
  a.guard.eval (s.read inp) = 1#1

def step (a : Action S) (inp : Env S.inps) (s : State S) : State S :=
  let scalars := writesIf (a.fires inp s) s inp a.writes s
  { scalars with next := (arrayWritesIf (a.fires inp s) s inp a.arrayWrites scalars).next }

/-- The public record form exposes scalar projections definitionally, preserving
    scalar interface proofs when a design gains memories. -/
theorem step_eq_arrayWritesIf (a : Action S) (inp : Env S.inps) (s : State S) :
    a.step inp s = arrayWritesIf (a.fires inp s) s inp a.arrayWrites
      (writesIf (a.fires inp s) s inp a.writes s) := by
  unfold step
  dsimp only
  generalize writesIf (a.fires inp s) s inp a.writes s = t
  have hr := arrayWritesIf_regs (a.fires inp s) s inp a.arrayWrites t
  have hw := arrayWritesIf_wires (a.fires inp s) s inp a.arrayWrites t
  have ha := arrayWritesIf_arrs (a.fires inp s) s inp a.arrayWrites t
  generalize hu : arrayWritesIf (a.fires inp s) s inp a.arrayWrites t = u at *
  cases t; cases u
  simp_all

theorem step_not_fires {a : Action S} {inp : Env S.inps} {s : State S}
    (h : a.fires inp s = false) : a.step inp s = s := by
  simp [step, h, writesIf_false]

end Action

namespace Sched

/-- Static footprint: which register / wire positions a schedule may write. -/
def regFp : Sched S → Nat → Bool
  | .skip, _ => false
  | .rule _ a, i => a.writes.any fun wr => match wr.dst with
      | .reg m => m.idx == i
      | .wire _ => false
  | .seq a b, i => a.regFp i || b.regFp i
  | .par a b, i => a.regFp i || b.regFp i

def wireFp : Sched S → Nat → Bool
  | .skip, _ => false
  | .rule _ a, i => a.writes.any fun wr => match wr.dst with
      | .reg _ => false
      | .wire m => m.idx == i
  | .seq a b, i => a.wireFp i || b.wireFp i
  | .par a b, i => a.wireFp i || b.wireFp i

def arrFp : Sched S → Nat → Bool
  | .skip, _ => false
  | .rule _ a, i => a.arrayWrites.any fun wr => wr.dst.idx == i
  | .seq a b, i => a.arrFp i || b.arrFp i
  | .par a b, i => a.arrFp i || b.arrFp i

/-- One cycle of the schedule, one rule at a time in source order. -/
def run (inp : Env S.inps) : Sched S → State S → State S
  | .skip, s => s
  | .rule _ a, s => a.step inp s
  | .seq a b, s => b.run inp (a.run inp s)
  | .par a b, s => State.select b.regFp b.wireFp b.arrFp (a.run inp s) (b.run inp s)

/-- Well-formed: the two sides of every `∥` write disjoint registers and
    wires and arrays. Without this, `run` would let the right side's (possibly
    disabled) static footprint overwrite the left side's writes. -/
def WF : Sched S → Prop
  | .skip | .rule _ _ => True
  | .seq a b => a.WF ∧ b.WF
  | .par a b => a.WF ∧ b.WF ∧
      (∀ i, ¬ (a.regFp i ∧ b.regFp i)) ∧ (∀ i, ¬ (a.wireFp i ∧ b.wireFp i)) ∧
      (∀ i, ¬ (a.arrFp i ∧ b.arrFp i))

end Sched

/-- A complete design: a schedule plus names, reset values and wire defaults. -/
structure Design (S : Sig) where
  regNames : HList (fun _ => String) S.regs
  wireNames : HList (fun _ => String) S.wires
  inpNames : HList (fun _ => String) S.inps
  /-- Wires visible as module outputs. -/
  outputs : List (Σ w, Mem S.wires w)
  reset : Env S.regs
  wireInit : Env S.wires
  sched : Sched S
  arrNames : HList (fun _ => String) S.arrs := arrayNamesDefault S.arrs

namespace Design

/-- One clock cycle: registers and inputs in, final state out. Wires start
    from their defaults; the returned wires are this cycle's output values. -/
def cycle (d : Design S) (inp : Env S.inps) (regs : Env S.regs)
    (arrs : Arrays S.arrs := Arrays.zero S.arrs) : State S :=
  d.sched.run inp ⟨regs, d.wireInit, arrs, arrs⟩

end Design

end XBlue
