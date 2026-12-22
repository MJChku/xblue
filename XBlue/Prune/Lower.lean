-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import XBlue.Lower.Correct
import XBlue.Prune

/-!
# P1: the lowered pruned design has the original outputs

`lower_run_outs`: with `rst` low, the lowered pruned design, run from the
state standing for the pruned reset state, gives the outputs of the original
rule design from its reset state. It composes the bisimulation step of
`lower_correct` (`Lower.step_spec`) with `Prune.outputs_equal`.
-/

namespace XBlue
namespace Prune

open Lower

variable {S : Sig}

/-- Pruned and original rule machines give the same outputs along inputs with `rst` low,
    from the states `execution` reaches. -/
theorem machine_outs_eq (d : Design S) (fuel : Nat) (inputs : Nat → Env S.inps) :
    ∀ (is : List (Array VB.Val)) (k : Nat),
    (∀ j (hj : j < is.length), inputs (k + j) = decodeInputs S is[j]) →
    (∀ i ∈ is, resetOf i = false) →
    (ruleMachine (run d fuel)).outs
      ⟨(execution (run d fuel) inputs k).regs, (execution (run d fuel) inputs k).next⟩ is =
    (ruleMachine d).outs ⟨(execution d inputs k).regs, (execution d inputs k).next⟩ is
  | [], _, _, _ => rfl
  | i :: is, k, hin, hrst => by
    have h0 : inputs k = decodeInputs S i := hin 0 (by simp)
    have hr : resetOf i = false := hrst i (by simp)
    simp only [VB.Mealy.outs]
    congr 1
    · -- the outputs of this cycle
      show (((run d fuel).outputs.map fun e => (⟨e.1, _⟩ : VB.Val))).toArray = _
      rw [run_outputs]
      congr 1
      refine List.map_congr_left fun e he => ?_
      have := outputs_equal d inputs k e he fuel
      simp only [] at this
      rw [← h0]
      congr 1
    · have ih := machine_outs_eq d fuel inputs is (k + 1)
        (fun j hj => by
          have := hin (j + 1) (by simp; omega)
          rw [show k + 1 + j = k + (j + 1) by omega]; simpa using this)
        (fun i' hi' => hrst i' (by simp [hi']))
      have e1 : (ruleMachine (run d fuel)).next
          ⟨(execution (run d fuel) inputs k).regs, (execution (run d fuel) inputs k).next⟩ i =
          ⟨(execution (run d fuel) inputs (k + 1)).regs, (execution (run d fuel) inputs (k + 1)).next⟩ := by
        simp only [ruleMachine, hr, Bool.false_eq_true, if_false, execution, h0]
      have e2 : (ruleMachine d).next
          ⟨(execution d inputs k).regs, (execution d inputs k).next⟩ i =
          ⟨(execution d inputs (k + 1)).regs, (execution d inputs (k + 1)).next⟩ := by
        simp only [ruleMachine, hr, Bool.false_eq_true, if_false, execution, h0]
      rw [e1, e2]; exact ih

/-- **P1.** With `rst` low, the lowered pruned design, from the state standing for the pruned
    reset state, gives the outputs of the original rule design from its reset state. -/
theorem lower_run_outs {S : Sig} (d : Design S) (fuel : Nat) (moduleName : String)
    (h : Lower.Sched.supported (Prune.run d fuel).sched = true)
    (s₀ : VB.FState)
    (h₀ : Lower.StateRel (Prune.run d fuel) moduleName s₀
      ⟨(Prune.run d fuel).reset, Arrays.zero S.arrs⟩)
    (is : List (Array VB.Val)) (hrst : ∀ i ∈ is, Lower.resetOf i = false) :
    (Lower.lower (Prune.run d fuel) moduleName).flatDen.outs s₀ is =
      (Lower.ruleMachine d).outs ⟨d.reset, Arrays.zero S.arrs⟩ is := by
  have hb : VB.Mealy.Bisim (Lower.lower (Prune.run d fuel) moduleName).flatDen
      (Lower.ruleMachine (Prune.run d fuel)) (Lower.StateRel (Prune.run d fuel) moduleName) :=
    fun s t hR i => Lower.step_spec _ moduleName h s t hR i
  rw [hb.outs is s₀ _ h₀]
  exact machine_outs_eq d fuel (fun n => Lower.decodeInputs S (is.getD n default)) is 0
    (fun j hj => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]) hrst

end Prune
end XBlue
