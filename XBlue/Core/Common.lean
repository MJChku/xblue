-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import XBlue.Reasoning.Interface
namespace XBlue.Common

variable {S : Sig}

/-- A checked positional handle; all generated uses discharge the lookup by `rfl`. -/
def memAt : (ws : List Nat) → (i w : Nat) → ws[i]? = some w → Mem ws w
  | [], _, _, h => by simp at h
  | a :: _, 0, w, h => by simp at h; subst w; exact .here
  | _ :: ws, i+1, w, h => .there (memAt ws i w h)

def readR {w : Nat} (m : Mem S.regs w) : RExpr S w := .var (.reg m)
def readW {w : Nat} (m : Mem S.wires w) : RExpr S w := .var (.wire m)
def readI {w : Nat} (m : Mem S.inps w) : RExpr S w := .var (.inp m)
def putR {w : Nat} (m : Mem S.regs w) (e : RExpr S w) : Write S := ⟨w, .reg m, e⟩
def putW {w : Nat} (m : Mem S.wires w) (e : RExpr S w) : Write S := ⟨w, .wire m, e⟩

/-- One combinational method. Its contract holds in any enclosing signature. -/
def drive {w : Nat} (m : Mem S.wires w) (e : RExpr S w) : Action S :=
  { writes := [putW m e] }

theorem drive_contract {w : Nat} (m : Mem S.wires w) (e : RExpr S w)
    (inputs : Env S.inps) (s : State S) :
    (drive m e |>.step inputs s).wires.get m = e.eval (s.read inputs) ∧
    (drive m e |>.step inputs s).regs = s.regs := by
  simp [drive, putW, Action.step, Action.fires, writesIf, arrayWritesIf, Expr.eval, State.write]

/-- A wire assignment leaves every other wire unchanged. -/
theorem drive_frame {w v : Nat} (m : Mem S.wires w) (other : Mem S.wires v)
    (hne : m.idx ≠ other.idx) (e : RExpr S w) (inputs : Env S.inps) (s : State S) :
    (drive m e |>.step inputs s).wires.get other = s.wires.get other := by
  simp [drive, putW, Action.step, Action.fires, writesIf, arrayWritesIf, Expr.eval, State.write,
    HList.get_set_ne _ _ _ _ hne]

/-- An instance of a scalar register, with an atomic update method. -/
structure Register (S : Sig) (w : Nat) where
  value : Mem S.regs w

namespace Register

def update {w : Nat} (r : Register S w) (e : RExpr S w) : Action S :=
  { writes := [putR r.value e] }

theorem update_contract {w : Nat} (r : Register S w) (e : RExpr S w)
    (inputs : Env S.inps) (s : State S) :
    (r.update e |>.step inputs s).regs.get r.value = e.eval (s.read inputs) ∧
    (r.update e |>.step inputs s).wires = s.wires := by
  simp [update, putR, Action.step, Action.fires, writesIf, arrayWritesIf, Expr.eval, State.write]
end Register

/-- A caller may combine a method with unrelated work without unfolding that
method. Only the reusable method contract and ownership/frame interface enter
this proof. The firing premises make the method's guard explicit. -/
theorem call_both_left_register {w : Nat} (own : Nat → Bool)
    (m : Mem S.regs w) (owned : own m.idx) (method neighbor : Action S)
    (inputs : Env S.inps) (s : State S) (value : BitVec w)
    (outside : ∀ wr ∈ neighbor.writes, wr.Outside own)
    (methodFires : method.fires inputs s = true)
    (callerFires : (method.both neighbor).fires inputs s = true)
    (contract : (method.step inputs s).regs.get m = value) :
    ((method.both neighbor).step inputs s).regs.get m = value := by
  have frame := step_both_left own method neighbor inputs s outside
  have selected := frame w m owned
  rw [callerFires] at selected
  change (writesIf (method.fires inputs s) s inputs method.writes s).regs.get m = value at contract
  rw [methodFires] at contract
  exact selected.trans contract

/-- Scalar logic bank defaults and names, without width casts. -/
def zeros : (ws : List Nat) → Env ws
  | [] => .nil
  | _ :: ws => .cons 0 (zeros ws)

/-- Lowest numbered asserted request wins; the fallback remains defined when
    every request is disabled, matching the specialized firtool arbiters. -/
def prioritySpec {w : Nat} : List (BitVec 1 × BitVec w) → BitVec w → BitVec w
  | [], fallback => fallback
  | (valid, value) :: rest, fallback =>
    if valid = 1#1 then value else prioritySpec rest fallback

def priorityMux {w : Nat} : List (RExpr S 1 × RExpr S w) → RExpr S w → RExpr S w
  | [], fallback => fallback
  | (valid, value) :: rest, fallback => .mux valid value (priorityMux rest fallback)

theorem priorityMux_eval {w : Nat} (requests : List (RExpr S 1 × RExpr S w))
    (fallback : RExpr S w) (inputs : Env S.inps) (s : State S) :
    (priorityMux requests fallback).eval (s.read inputs) =
      prioritySpec (requests.map fun (v, x) => (v.eval (s.read inputs), x.eval (s.read inputs)))
        (fallback.eval (s.read inputs)) := by
  induction requests with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨valid, value⟩
    simp only [priorityMux, Expr.eval, List.map_cons, prioritySpec, ih]

/-- Priority selection is independent of every request after the first winner. -/
theorem prioritySpec_winner {w : Nat} (earlier later : List (BitVec 1 × BitVec w))
    (value fallback : BitVec w) (disabled : ∀ p ∈ earlier, p.1 ≠ 1#1) :
    prioritySpec (earlier ++ (1#1, value) :: later) fallback = value := by
  induction earlier with
  | nil => simp [prioritySpec]
  | cons head tail ih =>
    simp only [List.cons_append, prioritySpec]
    rw [if_neg (disabled head (by simp))]
    exact ih (fun p hp => disabled p (List.mem_cons_of_mem _ hp))

/-- The reusable combinational arbiter method contract, for any payload width,
    request count, fallback, and placement in a parent design. -/
theorem drive_priority_contract {w : Nat} (out : Mem S.wires w)
    (requests : List (RExpr S 1 × RExpr S w)) (fallback : RExpr S w)
    (inputs : Env S.inps) (s : State S) :
    (drive out (priorityMux requests fallback) |>.step inputs s).wires.get out =
      prioritySpec (requests.map fun (v, x) => (v.eval (s.read inputs), x.eval (s.read inputs)))
        (fallback.eval (s.read inputs)) := by
  rw [(drive_contract out (priorityMux requests fallback) inputs s).1]
  exact priorityMux_eval requests fallback inputs s

end XBlue.Common
