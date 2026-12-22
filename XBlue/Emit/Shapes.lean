-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import XBlue.Emit.Check

/-!
# Shapes of the emitted top

`ShellShape C T` (a wiring-only shell around `C`) and its decidable check
`shellShapeb` with `shellShapeb_sound`. `XBlue/Emit/Shell.lean` proves that
shells of this shape are equivalent to their core. `shellPortsb` checks the
clock/reset/port-name convention of `Emit.shell` (a check, not proved).
-/

namespace XBlue
namespace Emit

open VB

/-- The core's input array, as the shell computes it from the shell's input array. -/
def shellIn (T : Module) (i : Array Val) : Array Val :=
  T.kidIns (T.start T.zeroState i) #[] 0

/-- The shape of a wiring-only shell around `C`. -/
def ShellShape (C T : Module) : Prop := ∃ inst : Inst,
  T.insts = #[inst] ∧ inst.module = C.name ∧ T.mems = #[] ∧ T.seq = #[] ∧
  (∀ d ∈ T.vars, d.isState = false ∧ d.init = none) ∧
  T.outputs.size = C.outputs.size ∧
  T.comb.toList = (List.range C.outputs.size).map (fun j => CombItem.instOut 0 j
    (.var (T.outputs.getD j 0) 0 (T.vars.getD (T.outputs.getD j 0) default).width)) ∧
  (∀ j, j < C.outputs.size → (T.vars.getD (T.outputs.getD j 0) default).width =
    (C.vars.getD (C.outputs.getD j 0) default).width) ∧
  (∀ j j', j < C.outputs.size → j' < C.outputs.size → T.outputs.getD j 0 = T.outputs.getD j' 0 → j = j') ∧
  (∀ a ∈ inst.ins, ∀ x ∈ a.e.reads, x ∉ T.outputs.toList)


def shellShapeb (C T : Module) : Bool :=
  decide (T.insts.size = 1) &&
  (match T.insts[0]? with
   | none => false
   | some inst =>
     inst.module == C.name && T.mems.isEmpty && T.seq.isEmpty &&
     T.vars.all (fun d => !d.isState && d.init.isNone) &&
     decide (T.outputs.size = C.outputs.size) &&
     decide (T.comb.size = C.outputs.size) &&
     (List.range C.outputs.size).all (fun j =>
       match T.comb[j]? with
       | some (.instOut k j' lv) => k == 0 && j' == j &&
           eqL lv (.var (T.outputs.getD j 0) 0 (T.vars.getD (T.outputs.getD j 0) default).width)
       | _ => false) &&
     (List.range C.outputs.size).all (fun j =>
       (T.vars.getD (T.outputs.getD j 0) default).width ==
         (C.vars.getD (C.outputs.getD j 0) default).width) &&
     (List.range C.outputs.size).all (fun j => (List.range C.outputs.size).all (fun j' =>
       T.outputs.getD j 0 != T.outputs.getD j' 0 || j == j')) &&
     inst.ins.all (fun a => a.e.reads.all (fun x => !T.outputs.contains x)))

theorem shellShapeb_sound {C T : Module} (h : shellShapeb C T = true) : ShellShape C T := by
  unfold shellShapeb at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  split at h2
  · simp at h2
  · rename_i inst hi
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range,
      Array.all_eq_true_iff_forall_mem, Array.isEmpty_iff, Bool.or_eq_true,
      bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at h2
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hmod, hmem⟩, hseq⟩, hv⟩, hos⟩, hcs⟩, hc⟩, hw⟩, hd⟩, hr⟩ := h2
    have hinsts : T.insts = #[inst] := by
      apply Array.ext (by simp [h1])
      intro k hk _
      have hk0 : k = 0 := by omega
      subst hk0
      have := hi
      rw [Array.getElem?_eq_getElem (by omega)] at this
      simpa using Option.some.inj this
    refine ⟨inst, hinsts, hmod, hmem, hseq, fun d hd' => ?_, hos, ?_, fun j hj => hw j hj,
      fun j j' hj hj' he => ?_, fun a ha x hx hxo => ?_⟩
    · have := hv d hd'
      simpa using this
    · refine List.ext_getElem (by simp [hcs]) (fun j h1' h2' => ?_)
      have hj : j < C.outputs.size := by simpa [hcs] using h1'
      have hcj := hc j hj
      have hg : T.comb[j]? = some T.comb[j] := Array.getElem?_eq_getElem (by simpa using h1')
      rw [hg] at hcj
      simp only [List.getElem_map, List.getElem_range, Array.getElem_toList]
      generalize T.comb[j] = it at hcj ⊢
      cases it with
      | instOut k j' lv =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hcj
        obtain ⟨⟨hk, hj'⟩, hl⟩ := hcj
        subst hk hj'
        rw [eqL_sound hl]
      | assign _ _ => simp at hcj
      | proc _ _ => simp at hcj
    · rcases hd j hj j' hj' with h | h
      · exact absurd he h
      · exact h
    · have := hr a ha x hx
      have hm : x ∈ T.outputs := Array.mem_toList_iff.1 hxo
      have h2 : T.outputs.contains x = true := by simpa using hm
      rw [h2] at this
      exact absurd this (by decide)


def asVar : AnyExpr → Option Nat
  | ⟨_, .var u _⟩ => some u
  | _ => none

def asConst : AnyExpr → Bool
  | ⟨_, .const _⟩ => true
  | _ => false

def asNotVar : AnyExpr → Option Nat
  | ⟨_, .un .not (.var u _)⟩ => some u
  | _ => none

/-- The clock/reset/port-name convention of `Emit.shell` (a check): input 0 of the core is the
    first clock (or constant 0), input 1 the active-low reset negated (or constant 0), and every
    other core input is driven by the shell input of the same name and width. -/
def shellPortsb (C T : Module) (clock : Option String) (rstName : Option String) : Bool :=
  match T.insts[0]? with
  | none => false
  | some inst =>
    let isIn (u : Nat) : Bool := T.inputs.contains u
    let nameOf (u : Nat) : String := (T.vars.getD u default).name
    decide (inst.ins.size = C.inputs.size) && decide (2 ≤ C.inputs.size) &&
    (match clock with
     | none => (inst.ins.getD 0 default |> asConst)
     | some c => ((inst.ins.getD 0 default |> asVar).map fun u => isIn u && nameOf u == c).getD false) &&
    (match rstName with
     | none => (inst.ins.getD 1 default |> asConst)
     | some n => ((inst.ins.getD 1 default |> asNotVar).map fun u => isIn u && nameOf u == n).getD false) &&
    (List.range C.inputs.size).all (fun j => j < 2 ||
      ((inst.ins.getD j default |> asVar).map fun u =>
        isIn u && nameOf u == (C.vars.getD (C.inputs.getD j 0) default).name &&
        (inst.ins.getD j default).w == (C.vars.getD (C.inputs.getD j 0) default).width).getD false)

end Emit
end XBlue
