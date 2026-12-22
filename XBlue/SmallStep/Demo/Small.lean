-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

/-
  Demo (issue #62) on a two-rule design: footprints and last writers close
  by `decide`, the edge lemma gives the next state, and the per-leaf
  invariant rule carries `count < 16` across every cycle.

    rule bump : w := r + 1
    rule save : r := w &&& 15        schedule: bump ≫ save
-/
import XBlue.SmallStep.Value
namespace XBlue.SmallStep.Demo.Small
open XBlue

def Sg : Sig := ⟨[8], [8], [], []⟩

def r : Mem Sg.regs 8 := .here
def w : Mem Sg.wires 8 := .here

def bump : Action Sg := { writes := [⟨8, .wire w, .binop .add (.var (.reg r)) (.const 1#8)⟩] }
def save : Action Sg := { writes := [⟨8, .reg r, .binop .and (.var (.wire w)) (.const 15#8)⟩] }

def D : Design Sg where
  regNames := .cons "r" .nil
  wireNames := .cons "w" .nil
  inpNames := .nil
  arrNames := .nil
  outputs := []
  reset := .cons 0#8 .nil
  wireInit := .cons 0#8 .nil
  sched := .rule "bump" bump ≫ .rule "save" save

/-! Computed footprints, decided without touching `Design.cycle`. -/
example : D.leaves.length = 2 := by decide
example : D.lastWriter Sched.regFp r.idx = some 1 := by decide
example : D.lastWriter Sched.wireFp w.idx = some 0 := by decide
example : (D.leaf 1).reads = ⟨[], [0], []⟩ := by decide
example : D.writesIn Sched.regFp 0 1 r.idx = false := by decide

/-- The register after a cycle (generic edge theorem, one `decide`). -/
theorem r_edge (inp : Env Sg.inps) (regs : Env Sg.regs) (arrs : Arrays Sg.arrs) :
    (D.cycle inp regs arrs).regs.get r = D.regNext 1 r inp regs (D.cycle inp regs arrs).wires arrs :=
  D.cycle_reg_edge inp regs arrs r (by decide) (by decide)

/-- The wire at point 1 (after `bump`) is `r + 1`, read on the start state. -/
theorem w_at_1 (inp : Env Sg.inps) (regs : Env Sg.regs) (arrs : Arrays Sg.arrs) :
    (D.point 1 inp regs arrs).wires.get w = regs.get r + 1#8 := by
  rw [show (1 : Nat) = 0 + 1 from rfl, D.point_succ]
  rfl

/-- The per-leaf invariant rule (`cycle_induction_at`, with
    `I k s := k = 2 → s.r < 16`): only the step of leaf 1 (`save`) has content. -/
theorem r_lt (inp : Env Sg.inps) (regs : Env Sg.regs) (arrs : Arrays Sg.arrs) :
    (D.cycle inp regs arrs).regs.get r < 16#8 := by
  refine D.cycle_induction_at inp regs arrs (fun k s => k = 2 → s.regs.get r < 16#8) (by simp) ?_ rfl
  intro k hk _ h2
  have : k = 1 := by simp [Design.leaves, Sched.leaves, D] at hk; omega
  subst this
  show (save.step inp _).regs.get r < 16#8
  rw [Action.reg_value save inp _ r _ rfl rfl]
  simp only [Expr.eval, Expr.binVal_and, BitVec.lt_def, BitVec.toNat_and]
  have := Nat.and_le_right (n := ((D.point 1 inp regs arrs).read inp 8 (Src.wire w)).toNat) (m := 15)
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this ⊢
  omega

/-- Every cycle from reset. -/
theorem r_lt_trace (arrs : Arrays Sg.arrs) (inputs : Nat → Env Sg.inps) (n : Nat) :
    (D.trace arrs inputs n).regs.get r < 16#8 :=
  D.trace_inv (fun regs _ => regs.get r < 16#8) arrs inputs (by decide)
    (fun inp regs arrs _ => r_lt inp regs arrs) n

end XBlue.SmallStep.Demo.Small
