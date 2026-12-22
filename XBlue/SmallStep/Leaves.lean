-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

/-
  XBlue.SmallStep.Leaves — the schedule as a sequence of small steps.

  `Design.cycle` (the reference semantics) runs the whole schedule tree at
  once. Here the tree is flattened along `≫` into its *leaves* (a rule, or a
  whole `∥` group; `skip` contributes nothing), and

      d.point k inp regs arrs   = the state after leaves 0 .. k-1
      d.leaf k                  = leaf k (`skip` past the end)

  `point_succ` is one small step; `point_end` (adequacy, for every design)
  says the last point is the cycle. `SmallStep` is the same as a relation on
  configurations `(position, state)`; `steps_end_iff` is its adequacy.

  `point_induction` / `cycle_induction` / `inv_cycle` / `trace_inv` are the
  per-leaf invariant rule: `I 0` at the start, each leaf moves `I k` to
  `I (k+1)`, and `I n` at the end gives the invariant of the next cycle.

  Nothing here ever unfolds a design's schedule: every theorem is proved once
  for all `d`.
-/
import XBlue.Reasoning.Symbolic
namespace XBlue

variable {S : Sig}

namespace Sched

/-- The leaves of a schedule: both sides of every `≫`, in order; a rule or a
    `∥` group is one leaf; `skip` has none. -/
def leaves : Sched S → List (Sched S)
  | .skip => []
  | .rule n a => [.rule n a]
  | .seq a b => a.leaves ++ b.leaves
  | .par a b => [.par a b]

/-- Run a list of leaves left to right. -/
def runList (inp : Env S.inps) (ls : List (Sched S)) (s : State S) : State S :=
  ls.foldl (fun t L => L.run inp t) s

@[simp] theorem runList_nil (inp : Env S.inps) (s : State S) : runList inp [] s = s := rfl

@[simp] theorem runList_cons (inp : Env S.inps) (L : Sched S) (ls : List (Sched S)) (s : State S) :
    runList inp (L :: ls) s = runList inp ls (L.run inp s) := rfl

theorem runList_append (inp : Env S.inps) (l₁ l₂ : List (Sched S)) (s : State S) :
    runList inp (l₁ ++ l₂) s = runList inp l₂ (runList inp l₁ s) := by
  simp only [runList, List.foldl_append]

/-- Running the leaves is running the schedule. -/
theorem runList_leaves (inp : Env S.inps) : ∀ (sc : Sched S) (s : State S),
    runList inp sc.leaves s = sc.run inp s
  | .skip, _ => rfl
  | .rule _ _, _ => rfl
  | .par _ _, _ => rfl
  | .seq a b, s => by
    rw [leaves, runList_append, runList_leaves inp a, runList_leaves inp b]; rfl

end Sched

namespace Design

/-- The schedule leaves of a design. -/
def leaves (d : Design S) : List (Sched S) := d.sched.leaves

/-- Leaf `k` (`skip` past the end, so that `point_succ` needs no bound). -/
def leaf (d : Design S) (k : Nat) : Sched S := d.leaves.getD k .skip

/-- The state after leaves `0 .. k-1` of one cycle (`point 0` = the start,
    `point d.leaves.length` = the cycle). -/
def point (d : Design S) (k : Nat) (inp : Env S.inps) (regs : Env S.regs)
    (arrs : Arrays S.arrs) : State S :=
  Sched.runList inp (d.leaves.take k) (d.start regs arrs)

variable (d : Design S) (inp : Env S.inps) (regs : Env S.regs) (arrs : Arrays S.arrs)

@[simp] theorem point_zero : d.point 0 inp regs arrs = d.start regs arrs := rfl

theorem leaf_of_lt {k : Nat} (h : k < d.leaves.length) : d.leaf k = d.leaves[k] := by
  simp [leaf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem leaf_of_ge {k : Nat} (h : d.leaves.length ≤ k) : d.leaf k = .skip := by
  simp [leaf, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

/-- **One small step.** -/
theorem point_succ (k : Nat) :
    d.point (k + 1) inp regs arrs = (d.leaf k).run inp (d.point k inp regs arrs) := by
  unfold point
  by_cases h : k < d.leaves.length
  · rw [List.take_succ_eq_append_getElem h, Sched.runList_append, leaf_of_lt d h]; rfl
  · have h' : d.leaves.length ≤ k := Nat.le_of_not_lt h
    rw [leaf_of_ge d h', List.take_of_length_le h', List.take_of_length_le (by omega)]; rfl

/-- The rest of the cycle from point `k`. -/
theorem cycle_eq_rest (k : Nat) :
    d.cycle inp regs arrs = Sched.runList inp (d.leaves.drop k) (d.point k inp regs arrs) := by
  unfold point
  rw [← Sched.runList_append, List.take_append_drop, leaves, Sched.runList_leaves]; rfl

theorem point_of_ge {k : Nat} (h : d.leaves.length ≤ k) :
    d.point k inp regs arrs = d.cycle inp regs arrs := by
  rw [cycle_eq_rest d inp regs arrs k, List.drop_of_length_le h]; rfl

/-- **Adequacy** (for every design): the points compose to `Design.cycle`. -/
theorem point_end : d.point d.leaves.length inp regs arrs = d.cycle inp regs arrs :=
  point_of_ge d inp regs arrs (Nat.le_refl _)

/-- The points between `j` and `k` are the leaves `j .. k-1` run from point `j`. -/
theorem point_add (j n : Nat) :
    d.point (j + n) inp regs arrs =
      Sched.runList inp ((d.leaves.drop j).take n) (d.point j inp regs arrs) := by
  unfold point
  rw [← Sched.runList_append, ← List.take_add]

/-! ### The relational form -/

/-- A configuration: how many leaves have run, and the state. -/
structure Config (S : Sig) where
  pos : Nat
  state : State S

/-- One small step: leaf `pos` runs. -/
inductive SmallStep (d : Design S) (inp : Env S.inps) : Config S → Config S → Prop
  | step {k : Nat} {s : State S} : k < d.leaves.length →
      SmallStep d inp ⟨k, s⟩ ⟨k + 1, (d.leaf k).run inp s⟩

theorem SmallStep.det {c c₁ c₂ : Config S} (h₁ : SmallStep d inp c c₁) (h₂ : SmallStep d inp c c₂) :
    c₁ = c₂ := by
  cases h₁; cases h₂; rfl

/-- The configurations reachable from the start of a cycle are exactly the points. -/
theorem steps_iff (c : Config S) :
    Relation.ReflTransGen (SmallStep d inp) ⟨0, d.start regs arrs⟩ c ↔
      c.pos ≤ d.leaves.length ∧ c.state = d.point c.pos inp regs arrs := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨Nat.zero_le _, rfl⟩
    | tail _ hs ih =>
      cases hs with
      | step hk =>
        obtain ⟨_, hst⟩ := ih
        exact ⟨hk, by simp only at hst ⊢; rw [point_succ, hst]⟩
  · rcases c with ⟨k, s⟩
    rintro ⟨hk, h⟩
    simp only at hk h
    subst h
    induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih =>
      refine Relation.ReflTransGen.tail (ih (by omega)) ?_
      rw [point_succ]
      exact SmallStep.step (by omega)

/-- **Adequacy, relational form.** -/
theorem steps_end_iff (s : State S) :
    Relation.ReflTransGen (SmallStep d inp) ⟨0, d.start regs arrs⟩ ⟨d.leaves.length, s⟩ ↔
      s = d.cycle inp regs arrs := by
  rw [steps_iff]
  simp only [Nat.le_refl, true_and]
  rw [point_end]

/-! ### The per-leaf invariant rule -/

/-- An invariant on points, carried leaf by leaf. -/
theorem point_induction (I : Nat → State S → Prop) (h0 : I 0 (d.start regs arrs))
    (hstep : ∀ k s, k < d.leaves.length → I k s → I (k + 1) ((d.leaf k).run inp s)) :
    ∀ k, k ≤ d.leaves.length → I k (d.point k inp regs arrs) := by
  intro k
  induction k with
  | zero => intro _; exact h0
  | succ k ih => intro hk; rw [point_succ]; exact hstep k _ (by omega) (ih (by omega))

/-- The same, read at the end of the cycle. -/
theorem cycle_induction (I : Nat → State S → Prop) (h0 : I 0 (d.start regs arrs))
    (hstep : ∀ k s, k < d.leaves.length → I k s → I (k + 1) ((d.leaf k).run inp s)) :
    I d.leaves.length (d.cycle inp regs arrs) := by
  rw [← point_end]; exact point_induction d inp regs arrs I h0 hstep _ (Nat.le_refl _)

/-- Variant that may use the exact state reached: the step hypothesis is only
    needed at the points themselves. -/
theorem cycle_induction_at (I : Nat → State S → Prop) (h0 : I 0 (d.start regs arrs))
    (hstep : ∀ k, k < d.leaves.length → I k (d.point k inp regs arrs) →
      I (k + 1) ((d.leaf k).run inp (d.point k inp regs arrs))) :
    I d.leaves.length (d.cycle inp regs arrs) := by
  refine cycle_induction d inp regs arrs (fun k s => s = d.point k inp regs arrs ∧ I k s)
    ⟨rfl, h0⟩ ?_ |>.2
  rintro k s hk ⟨rfl, hI⟩
  exact ⟨(point_succ d inp regs arrs k).symm, hstep k hk hI⟩

end Design

/-- **The per-leaf invariant rule, across clock edges.** `Inv` on (registers,
    arrays) at the start of a cycle gives `I … 0`; each leaf carries `I`; `I`
    after the last leaf gives `Inv` on what the clock edge stores. -/
theorem Design.inv_cycle (d : Design S) (Inv : Env S.regs → Arrays S.arrs → Prop)
    (I : Env S.inps → Env S.regs → Arrays S.arrs → Nat → State S → Prop)
    (h0 : ∀ inp regs arrs, Inv regs arrs → I inp regs arrs 0 (d.start regs arrs))
    (hstep : ∀ inp regs arrs k s, k < d.leaves.length → I inp regs arrs k s →
      I inp regs arrs (k + 1) ((d.leaf k).run inp s))
    (hend : ∀ inp regs arrs s, I inp regs arrs d.leaves.length s → Inv s.regs s.next)
    (inp : Env S.inps) (regs : Env S.regs) (arrs : Arrays S.arrs) (h : Inv regs arrs) :
    Inv (d.cycle inp regs arrs).regs (d.cycle inp regs arrs).next :=
  hend inp regs arrs _ (d.cycle_induction inp regs arrs (I inp regs arrs) (h0 inp regs arrs h)
    (hstep inp regs arrs))

/-- An invariant preserved by every cycle holds at every cycle from reset. -/
theorem Design.trace_inv (d : Design S) (Inv : Env S.regs → Arrays S.arrs → Prop)
    (arrs : Arrays S.arrs) (inputs : Nat → Env S.inps) (hreset : Inv d.reset arrs)
    (hcyc : ∀ inp regs arrs, Inv regs arrs → Inv (d.cycle inp regs arrs).regs (d.cycle inp regs arrs).next) :
    ∀ n, Inv (d.trace arrs inputs n).regs (d.trace arrs inputs n).next
  | 0 => hcyc _ _ _ hreset
  | n + 1 => hcyc _ _ _ (Design.trace_inv d Inv arrs inputs hreset hcyc n)

end XBlue
