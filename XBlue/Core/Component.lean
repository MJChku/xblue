-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

/-
  XBlue.Component — a module's interface as a first-class object.

  A `Component` is what a module exposes to proofs: the state it owns and an
  abstract view of that state. A method's contract says how one action moves
  the view. The combinators here lift contracts through the language:

      Contract.when        a.when e        guarded by e
      Contract.both_left   a.both b        b writes outside; guarded by b's guard
      Contract.both_right  b.both a        likewise
      Implements.rule      one rule
      Implements.seq       a ≫ b           relations compose
      Implements.par_left  a ∥ b           b outside: a's relation
      Implements.outside   any schedule    outside the component: view unchanged

  and `trace_inv` / `trace_step` turn "one schedule implements R" into "every
  cycle from reset satisfies R". Callers never unfold a method.

  The view is a function of committed state only: registers and the array
  contents the clock edge will store. That is what makes the end of one cycle
  and the start of the next the same view.
-/
import XBlue.Core.ArrayInterface
namespace XBlue

variable {S : Sig} {α : Type}

/-! ### Schedule frames -/

namespace Sched

theorem reg_frame (sc : Sched S) (inp : Env S.inps) (s : State S)
    {w : Nat} (m : Mem S.regs w) (outside : sc.regFp m.idx = false) :
    (sc.run inp s).regs.get m = s.regs.get m := by
  induction sc generalizing s with
  | skip => rfl
  | rule name a =>
    apply Action.step_reg_frame
    intro wr member
    have h := List.any_eq_false.mp outside wr member
    cases wr with
    | mk u dst val => cases dst <;> simpa only [Write.writesReg, Bool.not_eq_true] using h
  | seq a b ha hb =>
    have h : a.regFp m.idx = false ∧ b.regFp m.idx = false := by
      simpa only [Sched.regFp, Bool.or_eq_false_iff] using outside
    exact (hb _ h.2).trans (ha _ h.1)
  | par a b ha hb =>
    have h : a.regFp m.idx = false ∧ b.regFp m.idx = false := by
      simpa only [Sched.regFp, Bool.or_eq_false_iff] using outside
    simp only [Sched.run, State.select, HList.get_select, h.2, Bool.false_eq_true, if_false]
    exact ha _ h.1

theorem arr_frame (sc : Sched S) (inp : Env S.inps) (s : State S)
    {shape : ArrayShape} (m : Mem S.arrs shape) (outside : sc.arrFp m.idx = false) :
    (sc.run inp s).next.get m = s.next.get m := by
  induction sc generalizing s with
  | skip => rfl
  | rule name a =>
    refine array_step_outside (fun i => i == m.idx) a inp s ?_ shape m (by simp)
    intro wr member i hi same
    have h := List.any_eq_false.mp outside wr member
    simp only [beq_iff_eq] at hi
    subst hi
    simp [same] at h
  | seq a b ha hb =>
    have h : a.arrFp m.idx = false ∧ b.arrFp m.idx = false := by
      simpa only [Sched.arrFp, Bool.or_eq_false_iff] using outside
    exact (hb _ h.2).trans (ha _ h.1)
  | par a b ha hb =>
    have h : a.arrFp m.idx = false ∧ b.arrFp m.idx = false := by
      simpa only [Sched.arrFp, Bool.or_eq_false_iff] using outside
    simp only [Sched.run, State.select, HList.get_select, h.2, Bool.false_eq_true, if_false]
    exact ha _ h.1

private theorem writes_wire_frame (c : Bool) (pre : State S) (inp : Env S.inps)
    {w : Nat} (m : Mem S.wires w) (ws : List (Write S)) (t : State S)
    (outside : ∀ wr ∈ ws, (match wr.dst with
      | .wire n => n.idx == m.idx | .reg _ => false) = false) :
    (writesIf c pre inp ws t).wires.get m = t.wires.get m := by
  induction ws generalizing t with
  | nil => rfl
  | cons wr ws ih =>
    rw [writesIf, ih _ (fun x hx => outside x (List.mem_cons_of_mem _ hx))]
    have h := outside wr List.mem_cons_self
    cases wr with
    | mk u dst val => cases dst with
      | reg n => rfl
      | wire n => exact HList.get_set_ne _ _ _ _ (by simpa using h)

/-- A wire no later rule writes keeps its value: how a value latched early in
    the cycle stays known to the rules after it. -/
theorem wire_frame (sc : Sched S) (inp : Env S.inps) (s : State S)
    {w : Nat} (m : Mem S.wires w) (outside : sc.wireFp m.idx = false) :
    (sc.run inp s).wires.get m = s.wires.get m := by
  induction sc generalizing s with
  | skip => rfl
  | rule name a =>
    apply writes_wire_frame
    intro wr member
    have h := List.any_eq_false.mp outside wr member
    cases wr with
    | mk u dst val => cases dst <;> simpa only [Bool.not_eq_true] using h
  | seq a b ha hb =>
    have h : a.wireFp m.idx = false ∧ b.wireFp m.idx = false := by
      simpa only [Sched.wireFp, Bool.or_eq_false_iff] using outside
    exact (hb _ h.2).trans (ha _ h.1)
  | par a b ha hb =>
    have h : a.wireFp m.idx = false ∧ b.wireFp m.idx = false := by
      simpa only [Sched.wireFp, Bool.or_eq_false_iff] using outside
    simp only [Sched.run, State.select, HList.get_select, h.2, Bool.false_eq_true, if_false]
    exact ha _ h.1

/-- The schedule writes none of the owned registers or arrays. -/
def Outside (own : Ownership) (sc : Sched S) : Prop :=
  (∀ i, own.registers i = true → sc.regFp i = false) ∧
  (∀ i, own.arrays i = true → sc.arrFp i = false)

end Sched

/-- Agreement on what the clock edge will store: owned registers and arrays. -/
def Committed (own : Ownership) (s t : State S) : Prop :=
  Agree own.registers s t ∧ ArrayAgree own.arrays s t

theorem Committed.refl (own : Ownership) (s : State S) : Committed own s s :=
  ⟨Agree.refl s, ArrayAgree.refl _ s⟩

theorem Sched.Outside.committed {own : Ownership} {sc : Sched S} (h : sc.Outside own)
    (inp : Env S.inps) (s : State S) : Committed own (sc.run inp s) s :=
  ⟨fun _ m hm => sc.reg_frame inp s m (h.1 _ hm), fun _ m hm => sc.arr_frame inp s m (h.2 _ hm)⟩

/-- A parallel side that stays outside does not affect the owned state. -/
theorem Sched.par_left_committed {own : Ownership} {a b : Sched S} (hb : b.Outside own)
    (inp : Env S.inps) (s : State S) :
    Committed own ((a ∥ b).run inp s) (a.run inp s) := by
  refine ⟨fun _ m hm => ?_, fun _ m hm => ?_⟩
  · simp only [Sched.run, State.select, HList.get_select, hb.1 _ hm, Bool.false_eq_true, if_false]
  · simp only [Sched.run, State.select, HList.get_select, hb.2 _ hm, Bool.false_eq_true, if_false]

theorem Sched.par_right_committed {own : Ownership} {a b : Sched S} (ha : a.Outside own)
    (inp : Env S.inps) (s : State S) :
    Committed own ((a ∥ b).run inp s) (b.run inp s) := by
  refine ⟨fun _ m hm => ?_, fun _ m hm => ?_⟩
  · simp only [Sched.run, State.select, HList.get_select]
    split
    · rfl
    · rename_i hb
      rw [a.reg_frame inp s m (ha.1 _ hm), b.reg_frame inp s m (by simpa using hb)]
  · simp only [Sched.run, State.select, HList.get_select]
    split
    · rfl
    · rename_i hb
      rw [a.arr_frame inp s m (ha.2 _ hm), b.arr_frame inp s m (by simpa using hb)]

/-! ### Actions under `when` and `both` -/

namespace Action

theorem step_congr {a b : Action S} {inp : Env S.inps} {s : State S}
    (hw : a.writes = b.writes) (ha : a.arrayWrites = b.arrayWrites)
    (hf : a.fires inp s = b.fires inp s) : a.step inp s = b.step inp s := by
  simp only [step, hw, ha, hf]

private theorem and_one : ∀ x y : BitVec 1, (x &&& y = 1#1) = (x = 1#1 ∧ y = 1#1) := by decide

theorem fires_when (e : RExpr S 1) (a : Action S) (inp : Env S.inps) (s : State S) :
    (a.when e).fires inp s = (decide (e.eval (s.read inp) = 1#1) && a.fires inp s) := by
  simp only [fires, when, Expr.eval, Expr.binVal, and_one]
  simp

theorem fires_both (a b : Action S) (inp : Env S.inps) (s : State S) :
    (a.both b).fires inp s = (a.fires inp s && b.fires inp s) := by
  simp only [fires, both, Expr.eval, Expr.binVal, and_one]
  simp

/-- `when` either runs the action or does nothing. -/
theorem step_when (e : RExpr S 1) (a : Action S) (inp : Env S.inps) (s : State S) :
    (a.when e).step inp s = if e.eval (s.read inp) = 1#1 then a.step inp s else s := by
  split
  · rename_i he
    exact step_congr rfl rfl (by simp [fires_when, he])
  · rename_i he
    exact step_not_fires (by simp [fires_when, he])

/-- A method on the left of `both`, with the other side outside the owned
    state: as if the method alone ran under the other side's guard. -/
theorem both_left_committed (own : Ownership) (a b : Action S) (inp : Env S.inps) (s : State S)
    (regs : ∀ wr ∈ b.writes, wr.Outside own.registers)
    (arrays : ∀ wr ∈ b.arrayWrites, wr.Outside own.arrays) :
    Committed own ((a.both b).step inp s) ((a.when b.guard).step inp s) := by
  have same : (a.both b).step inp s = ((a.when b.guard).both b).step inp s :=
    step_congr rfl rfl (by
      simp only [fires_both, fires_when]
      cases a.fires inp s <;> simp [fires])
  rw [same]
  have h := owned_step_both_left own (a.when b.guard) b inp s regs arrays (by
    simp only [fires_both, fires_when]
    cases a.fires inp s <;> simp [fires])
  exact ⟨h.1, h.2.2⟩

theorem both_right_committed (own : Ownership) (a b : Action S) (inp : Env S.inps) (s : State S)
    (regs : ∀ wr ∈ b.writes, wr.Outside own.registers)
    (arrays : ∀ wr ∈ b.arrayWrites, wr.Outside own.arrays) :
    Committed own ((b.both a).step inp s) ((a.when b.guard).step inp s) := by
  have same : (b.both a).step inp s = (b.both (a.when b.guard)).step inp s :=
    step_congr rfl rfl (by
      simp only [fires_both, fires_when]
      cases a.fires inp s <;> simp [fires])
  rw [same]
  have h := owned_step_both_right own (a.when b.guard) b inp s regs arrays (by
    simp only [fires_both, fires_when]
    cases a.fires inp s <;> simp [fires])
  exact ⟨h.1, h.2.2⟩

end Action

/-! ### Components and contracts -/

/-- What a module exposes to proofs: the state it owns and a view of it. -/
structure Component (S : Sig) (α : Type) where
  own : Ownership
  view : State S → α
  /-- The view is a function of committed owned state only. -/
  view_congr : ∀ s t : State S, Committed own s t → view s = view t

/-- How one step of the view may move, given the inputs and the starting state. -/
abbrev Step (S : Sig) (α : Type) := Env S.inps → State S → α → α → Prop

/-- `R` when `g` holds in the starting state; otherwise the view stays put. -/
def Step.guarded (g : RExpr S 1) (R : Step S α) : Step S α := fun inp s x y =>
  (g.eval (s.read inp) = 1#1 → R inp s x y) ∧ (g.eval (s.read inp) ≠ 1#1 → y = x)

namespace Component

variable (c : Component S α) (Inv : α → Prop)

/-- A method contract: from any state satisfying the invariant, the action
    keeps the invariant and moves the view as `R` says. -/
def Contract (a : Action S) (R : Step S α) : Prop :=
  ∀ inp s, Inv (c.view s) → Inv (c.view (a.step inp s)) ∧ R inp s (c.view s) (c.view (a.step inp s))

/-- The same judgement for a whole schedule. -/
def Implements (sc : Sched S) (R : Step S α) : Prop :=
  ∀ inp s, Inv (c.view s) → Inv (c.view (sc.run inp s)) ∧ R inp s (c.view s) (c.view (sc.run inp s))

variable {c Inv}

/-- It is enough to prove a contract for the case where the action fires. -/
theorem Contract.of_fires {a : Action S} {R : Step S α}
    (h : ∀ inp s, Inv (c.view s) → a.guard.eval (s.read inp) = 1#1 →
      Inv (c.view (a.step inp s)) ∧ R inp s (c.view s) (c.view (a.step inp s))) :
    c.Contract Inv a (Step.guarded a.guard R) := by
  intro inp s hinv
  by_cases hg : a.guard.eval (s.read inp) = 1#1
  · have := h inp s hinv hg
    exact ⟨this.1, fun _ => this.2, fun hn => absurd hg hn⟩
  · have stay : a.step inp s = s := Action.step_not_fires (by simp [Action.fires, hg])
    rw [stay]
    exact ⟨hinv, fun hy => absurd hy hg, fun _ => rfl⟩

theorem Contract.mono {a : Action S} {R R' : Step S α} (h : c.Contract Inv a R)
    (hR : ∀ inp s x y, Inv x → R inp s x y → R' inp s x y) : c.Contract Inv a R' :=
  fun inp s hinv => ⟨(h inp s hinv).1, hR _ _ _ _ hinv (h inp s hinv).2⟩

/-- A caller's enable condition. -/
theorem Contract.when {a : Action S} {R : Step S α} (h : c.Contract Inv a R) (e : RExpr S 1) :
    c.Contract Inv (a.when e) (Step.guarded e R) := by
  intro inp s hinv
  rw [Action.step_when]
  by_cases he : e.eval (s.read inp) = 1#1
  · simp only [he, if_true]
    exact ⟨(h inp s hinv).1, fun _ => (h inp s hinv).2, fun hn => absurd he hn⟩
  · simp only [he, if_false]
    exact ⟨hinv, fun hy => absurd hy he, fun _ => rfl⟩

/-- Calling the method alongside writes outside the component. -/
theorem Contract.both_left {a : Action S} {R : Step S α} (h : c.Contract Inv a R) (b : Action S)
    (regs : ∀ wr ∈ b.writes, wr.Outside c.own.registers)
    (arrays : ∀ wr ∈ b.arrayWrites, wr.Outside c.own.arrays) :
    c.Contract Inv (a.both b) (Step.guarded b.guard R) := by
  intro inp s hinv
  rw [c.view_congr _ _ (Action.both_left_committed c.own a b inp s regs arrays)]
  exact h.when b.guard inp s hinv

theorem Contract.both_right {a : Action S} {R : Step S α} (h : c.Contract Inv a R) (b : Action S)
    (regs : ∀ wr ∈ b.writes, wr.Outside c.own.registers)
    (arrays : ∀ wr ∈ b.arrayWrites, wr.Outside c.own.arrays) :
    c.Contract Inv (b.both a) (Step.guarded b.guard R) := by
  intro inp s hinv
  rw [c.view_congr _ _ (Action.both_right_committed c.own a b inp s regs arrays)]
  exact h.when b.guard inp s hinv

/-- A rule is its action's contract. -/
theorem Implements.rule {a : Action S} {R : Step S α} (h : c.Contract Inv a R) (name : String) :
    c.Implements Inv (.rule name a) R := h

/-- Schedules outside the component leave its view alone. -/
theorem Implements.outside {sc : Sched S} (h : sc.Outside c.own) :
    c.Implements Inv sc (fun _ _ x y => y = x) := by
  intro inp s hinv
  have e := c.view_congr _ _ (h.committed inp s)
  rw [e]
  exact ⟨hinv, rfl⟩

/-- Chaining: the second relation sees the state the first produced. -/
theorem Implements.seq {a b : Sched S} {Ra Rb : Step S α} (ha : c.Implements Inv a Ra)
    (hb : c.Implements Inv b Rb) :
    c.Implements Inv (a ≫ b) (fun inp s x z => ∃ y, Ra inp s x y ∧ Rb inp (a.run inp s) y z) := by
  intro inp s hinv
  have h1 := ha inp s hinv
  have h2 := hb inp (a.run inp s) h1.1
  exact ⟨h2.1, _, h1.2, h2.2⟩

theorem Implements.par_left {a b : Sched S} {R : Step S α} (ha : c.Implements Inv a R)
    (hb : b.Outside c.own) : c.Implements Inv (a ∥ b) R := by
  intro inp s hinv
  rw [c.view_congr _ _ (Sched.par_left_committed hb inp s)]
  exact ha inp s hinv

theorem Implements.par_right {a b : Sched S} {R : Step S α} (ha : a.Outside c.own)
    (hb : c.Implements Inv b R) : c.Implements Inv (a ∥ b) R := by
  intro inp s hinv
  rw [c.view_congr _ _ (Sched.par_right_committed ha inp s)]
  exact hb inp s hinv

theorem Implements.mono {sc : Sched S} {R R' : Step S α} (h : c.Implements Inv sc R)
    (hR : ∀ inp s x y, Inv x → R inp s x y → R' inp s x y) : c.Implements Inv sc R' :=
  fun inp s hinv => ⟨(h inp s hinv).1, hR _ _ _ _ hinv (h inp s hinv).2⟩

end Component

/-! ### From one cycle to every cycle -/

namespace Design

/-- The state a cycle starts from. -/
def start (d : Design S) (regs : Env S.regs) (arrs : Arrays S.arrs) : State S :=
  ⟨regs, d.wireInit, arrs, arrs⟩

theorem cycle_eq (d : Design S) (inp : Env S.inps) (regs : Env S.regs) (arrs : Arrays S.arrs) :
    d.cycle inp regs arrs = d.sched.run inp (d.start regs arrs) := rfl

/-- The state before the clock edge of each cycle, from reset. Array contents
    start arbitrary: SRAMs are not reset. -/
def trace (d : Design S) (arrs : Arrays S.arrs) (inputs : Nat → Env S.inps) : Nat → State S
  | 0 => d.cycle (inputs 0) d.reset arrs
  | n + 1 => d.cycle (inputs (n + 1)) (trace d arrs inputs n).regs (trace d arrs inputs n).next

end Design

namespace Component

variable {c : Component S α} {Inv : α → Prop}

/-- Crossing a clock edge does not change the view. -/
theorem view_edge (c : Component S α) (d : Design S) (s : State S) :
    c.view (d.start s.regs s.next) = c.view s :=
  c.view_congr _ _ ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- **The invariant holds at every cycle from reset.** -/
theorem trace_inv {d : Design S} {R : Step S α} (h : c.Implements Inv d.sched R)
    (arrs : Arrays S.arrs) (inputs : Nat → Env S.inps)
    (init : Inv (c.view (d.start d.reset arrs))) :
    ∀ n, Inv (c.view (d.trace arrs inputs n))
  | 0 => (h (inputs 0) _ init).1
  | n + 1 => by
    have ih := trace_inv h arrs inputs init n
    exact (h (inputs (n + 1)) (d.start _ _) (by rw [view_edge]; exact ih)).1

/-- **Every cycle's view change satisfies the schedule's relation.** -/
theorem trace_step {d : Design S} {R : Step S α} (h : c.Implements Inv d.sched R)
    (arrs : Arrays S.arrs) (inputs : Nat → Env S.inps)
    (init : Inv (c.view (d.start d.reset arrs))) (n : Nat) :
    R (inputs (n + 1)) (d.start (d.trace arrs inputs n).regs (d.trace arrs inputs n).next)
      (c.view (d.trace arrs inputs n)) (c.view (d.trace arrs inputs (n + 1))) := by
  have hinv := trace_inv h arrs inputs init n
  have step := (h (inputs (n + 1)) (d.start (d.trace arrs inputs n).regs
    (d.trace arrs inputs n).next) (by rw [view_edge]; exact hinv)).2
  rw [view_edge] at step
  exact step

end Component

end XBlue
