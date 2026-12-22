-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

/-
  XBlue.Symbolic — read a register or wire value off the rule source.

  `lastWire m ws` / `lastReg m ws` find the last write to `m` in a write list,
  computed from syntax. With it, the value an action leaves in `m` is a lemma
  whose side condition closes by `rfl`; callers never split a write list by
  hand or name a position in it.
-/
import XBlue.Core.Component
namespace XBlue

variable {S : Sig}

namespace Mem

/-- Two indices into one list point at the same slot; then their widths agree. -/
def same? {ι : Type} : {ws : List ι} → {u w : ι} → Mem ws u → Mem ws w → Option (PLift (u = w))
  | _, _, _, .here, .here => some ⟨rfl⟩
  | _, _, _, .there a, .there b => same? a b
  | _, _, _, _, _ => none

theorem same?_some {ι : Type} : {ws : List ι} → {u w : ι} → (a : Mem ws u) → (b : Mem ws w) →
    (h : PLift (u = w)) → a.same? b = some h → h.down ▸ a = b
  | _, _, _, .here, .here, _, _ => rfl
  | _, _, _, .there a, .there b, h, e => by
    have := same?_some a b h e
    cases h with
    | up h => subst h; simp only at this ⊢; rw [this]
  | _, _, _, .here, .there _, _, e => nomatch e
  | _, _, _, .there _, .here, _, e => nomatch e

theorem same?_none {ι : Type} : {ws : List ι} → {u w : ι} → (a : Mem ws u) → (b : Mem ws w) →
    a.same? b = none → a.idx ≠ b.idx
  | _, _, _, .here, .here, e => nomatch e
  | _, _, _, .there a, .there b, e => by
    have := same?_none a b e
    simp only [idx]; omega
  | _, _, _, .here, .there _, _ => by simp [idx]
  | _, _, _, .there _, .here, _ => by simp [idx]

end Mem

namespace Write

def wireVal? {w : Nat} (m : Mem S.wires w) : Write S → Option (RExpr S w)
  | ⟨_, .wire n, v⟩ => (n.same? m).map fun (h : PLift (_ = w)) => h.down ▸ v
  | ⟨_, .reg _, _⟩ => none

def regVal? {w : Nat} (m : Mem S.regs w) : Write S → Option (RExpr S w)
  | ⟨_, .reg n, v⟩ => (n.same? m).map fun (h : PLift (_ = w)) => h.down ▸ v
  | ⟨_, .wire _, _⟩ => none

end Write

/-- The last write to wire `m` in `ws`, read from syntax. -/
def lastWire {w : Nat} (m : Mem S.wires w) : List (Write S) → Option (RExpr S w)
  | [] => none
  | wr :: ws => (lastWire m ws).or (wr.wireVal? m)

/-- The last write to register `m` in `ws`, read from syntax. -/
def lastReg {w : Nat} (m : Mem S.regs w) : List (Write S) → Option (RExpr S w)
  | [] => none
  | wr :: ws => (lastReg m ws).or (wr.regVal? m)

private theorem eval_cast {u w : Nat} (h : u = w) (v : RExpr S u) (env : ∀ w, Src S w → BitVec w) :
    (h ▸ v).eval env = h ▸ v.eval env := by
  subst h; rfl

theorem writesIf_wire (pre : State S) (inp : Env S.inps) {w : Nat} (m : Mem S.wires w) :
    ∀ (ws : List (Write S)) (t : State S),
    (writesIf true pre inp ws t).wires.get m =
      match lastWire m ws with
      | some e => e.eval (pre.read inp)
      | none => t.wires.get m
  | [], _ => rfl
  | wr :: ws, t => by
    rw [writesIf, writesIf_wire pre inp m ws]
    simp only [lastWire]
    cases hl : lastWire m ws with
    | some e => rfl
    | none =>
      simp only [Option.none_or, if_true]
      rcases wr with ⟨u, dst, v⟩
      cases dst with
      | reg n => rfl
      | wire n =>
        simp only [Write.wireVal?]
        cases hs : n.same? m with
        | none =>
          simp only [Option.map_none]
          exact HList.get_set_ne _ _ _ _ (Mem.same?_none n m hs)
        | some h =>
          have := Mem.same?_some n m h hs
          rcases h with ⟨h⟩
          subst h; subst this
          simp only [Option.map_some, State.write, HList.get_set_same]

theorem writesIf_reg (pre : State S) (inp : Env S.inps) {w : Nat} (m : Mem S.regs w) :
    ∀ (ws : List (Write S)) (t : State S),
    (writesIf true pre inp ws t).regs.get m =
      match lastReg m ws with
      | some e => e.eval (pre.read inp)
      | none => t.regs.get m
  | [], _ => rfl
  | wr :: ws, t => by
    rw [writesIf, writesIf_reg pre inp m ws]
    simp only [lastReg]
    cases hl : lastReg m ws with
    | some e => rfl
    | none =>
      simp only [Option.none_or, if_true]
      rcases wr with ⟨u, dst, v⟩
      cases dst with
      | wire n => rfl
      | reg n =>
        simp only [Write.regVal?]
        cases hs : n.same? m with
        | none =>
          simp only [Option.map_none]
          exact HList.get_set_ne _ _ _ _ (Mem.same?_none n m hs)
        | some h =>
          have := Mem.same?_some n m h hs
          rcases h with ⟨h⟩
          subst h; subst this
          simp only [Option.map_some, State.write, HList.get_set_same]

namespace Action

/-- A firing action leaves in wire `m` the last value its source writes there. -/
theorem wire_value (a : Action S) (inp : Env S.inps) (s : State S)
    {w : Nat} (m : Mem S.wires w) (e : RExpr S w)
    (last : lastWire m a.writes = some e) (fires : a.fires inp s = true) :
    (a.step inp s).wires.get m = e.eval (s.read inp) := by
  have h := writesIf_wire s inp m a.writes s
  rw [last] at h
  simp only [Action.step, fires]
  exact h

/-- An action whose source never writes wire `m` leaves it alone. -/
theorem wire_unwritten (a : Action S) (inp : Env S.inps) (s : State S)
    {w : Nat} (m : Mem S.wires w) (none : lastWire m a.writes = none) :
    (a.step inp s).wires.get m = s.wires.get m := by
  cases f : a.fires inp s
  · simp only [Action.step, f, writesIf_false]
  · have h := writesIf_wire s inp m a.writes s
    rw [none] at h
    simp only [Action.step, f]
    exact h

/-- A firing action leaves in register `m` the last value its source writes there. -/
theorem reg_value (a : Action S) (inp : Env S.inps) (s : State S)
    {w : Nat} (m : Mem S.regs w) (e : RExpr S w)
    (last : lastReg m a.writes = some e) (fires : a.fires inp s = true) :
    (a.step inp s).regs.get m = e.eval (s.read inp) := by
  have h := writesIf_reg s inp m a.writes s
  rw [last] at h
  simp only [Action.step, fires]
  exact h

/-- Unguarded actions always fire. -/
theorem fires_const (a : Action S) (inp : Env S.inps) (s : State S)
    (h : a.guard = .const 1#1) : a.fires inp s = true := by
  simp [Action.fires, h, Expr.eval]

end Action

/-! ### Operator values as plain `BitVec` operations -/

namespace Expr
variable {w : Nat} (x y : BitVec w)
@[simp] theorem binVal_and : binVal .and x y = x &&& y := rfl
@[simp] theorem binVal_or : binVal .or x y = x ||| y := rfl
@[simp] theorem binVal_xor : binVal .xor x y = x ^^^ y := rfl
@[simp] theorem binVal_add : binVal .add x y = x + y := rfl
@[simp] theorem binVal_sub : binVal .sub x y = x - y := rfl
@[simp] theorem cmpVal_eq : cmpVal .eq x y = if x = y then 1#1 else 0#1 := by
  simp only [cmpVal]
@[simp] theorem cmpVal_ne : cmpVal .ne x y = if x = y then 0#1 else 1#1 := by
  simp only [cmpVal]
end Expr


/-! ### The first rule of a chain -/

namespace Sched

/-- Split a left-nested chain into its first rule and the rest. -/
def peel : Sched S → Sched S × Sched S
  | .seq a b => ((peel a).1, (peel a).2 ≫ b)
  | x => (x, .skip)

theorem peel_run (sc : Sched S) (inp : Env S.inps) (s : State S) :
    (sc.peel.2).run inp ((sc.peel.1).run inp s) = sc.run inp s := by
  induction sc generalizing s with
  | seq a b ha _ => simp only [peel, run, ha]
  | skip => rfl
  | rule _ _ => rfl
  | par _ _ _ _ => rfl

/-- A wire written by the first rule of a chain and by no later rule keeps that rule's value. -/
theorem first_wire (sc : Sched S) (inp : Env S.inps) (s : State S) {w : Nat} (m : Mem S.wires w)
    (a : Action S) (name : String) (first : sc.peel.1 = .rule name a)
    (e : RExpr S w) (last : lastWire m a.writes = some e) (fires : a.fires inp s = true)
    (rest : sc.peel.2.wireFp m.idx = false) :
    (sc.run inp s).wires.get m = e.eval (s.read inp) := by
  rw [← peel_run, first, wire_frame _ inp _ m rest]
  exact Action.wire_value a inp s m e last fires

end Sched

end XBlue
