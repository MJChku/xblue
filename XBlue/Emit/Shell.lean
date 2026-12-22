-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import XBlue.Emit.Valid
import XBlue.Emit.Shapes
import VB.Proof.Ports
import VB.Proof.EvalReads
import VB.Proof.WellShaped
import VB.Proof.FlatState

/-!
# The shell: a wiring-only module around the core

`ShellShape C T`: `T` has one instance, of `C`, no state, no memories and no
clocked blocks; its combinational items copy the instance's outputs to its
outputs in order, and the instance's input expressions read only `T`'s
non-output variables. `shell_equiv`: `T`'s hierarchical semantics is `C`'s
machine with its inputs transformed by `shellIn T`.
-/

namespace XBlue
namespace Emit

open VB

theorem val_eta (v : Val) (w : Nat) (h : v.w = w) : (⟨w, v.get w⟩ : Val) = v := by
  obtain ⟨w0, bv⟩ := v
  simp only at h
  subst h
  simp [Val.get]

theorem envOK_w_all (m : Module) (ρ : VB.Env) (h : m.envOK ρ) (x : Nat) :
    (ρ.getD x default).w = (m.vars.getD x default).width := by
  by_cases hx : x < ρ.size
  · rw [Array.getD_of_lt' _ _ _ hx]
    have := h.2 x hx
    rw [this, Module.vars_getElem!_eq]
  · have hx' : ¬ x < m.vars.size := by rw [← h.1]; exact hx
    rw [Array.getD_of_ge _ _ _ hx, Array.getD_of_ge _ _ _ hx']
    rfl

theorem start_const (T : Module) (hns : ∀ d ∈ T.vars, d.isState = false) (s s' : FState) (i : Array Val) :
    T.start s i = T.start s' i := by
  have : T.startBase s = T.startBase s' := by
    unfold Module.startBase
    apply Array.ext (by simp)
    intro k h1 h2
    simp only [Array.getElem_mapIdx]
    have := hns _ (Array.getElem_mem (by simpa using h1))
    simp [this]
  unfold Module.start
  rw [this]

/-- The variable of output `j` of the shell. -/
abbrev outVar (T : Module) (j : Nat) : Nat := T.outputs.getD j 0

abbrev outW (T : Module) (j : Nat) : Nat := (T.vars.getD (T.outputs.getD j 0) default).width

theorem kidIns_stable (T : Module) (inst : Inst) (hinst : T.insts[0]? = some inst) (μ : VB.Mems)
    (ρ ρ' : VB.Env) (h : ∀ a ∈ inst.ins, ∀ x ∈ a.e.reads, ρ.getD x default = ρ'.getD x default) :
    T.kidIns ρ μ 0 = T.kidIns ρ' μ 0 := by
  unfold Module.kidIns
  rw [hinst]
  simp only []
  apply Array.ext (by simp)
  intro k h1 h2
  simp only [Array.getElem_map]
  have hk : k < inst.ins.size := by simpa using h1
  rw [Expr.eval_congr (inst.ins[k]).e ρ ρ' μ (h _ (Array.getElem_mem hk))]

/-- The comb fold of the shell. -/
theorem comb_fold (T : Module) (inst : Inst) (hinst : T.insts[0]? = some inst) (n : Nat)
    (hn : T.outputs.size = n)
    (hdist : ∀ j j', j < n → j' < n → outVar T j = outVar T j' → j = j')
    (hreads : ∀ a ∈ inst.ins, ∀ x ∈ a.e.reads, x ∉ T.outputs.toList)
    (μ : VB.Mems) (kout : Nat → Array Val → Array Val) (ρ0 : VB.Env) (hρ0 : T.envOK ρ0) :
    ∀ m, m ≤ n →
    T.envOK (((List.range m).map (fun j => CombItem.instOut 0 j (.var (outVar T j) 0 (outW T j)))).foldl
        (T.combStep μ kout) ρ0) ∧
    (∀ y, (∀ j, j < m → outVar T j ≠ y) →
      (((List.range m).map (fun j => CombItem.instOut 0 j (.var (outVar T j) 0 (outW T j)))).foldl
        (T.combStep μ kout) ρ0).getD y default = ρ0.getD y default) ∧
    (∀ j, j < m →
      (((List.range m).map (fun j => CombItem.instOut 0 j (.var (outVar T j) 0 (outW T j)))).foldl
        (T.combStep μ kout) ρ0).getD (outVar T j) default =
      ⟨outW T j, ((kout 0 (T.kidIns ρ0 μ 0)).getD j default).get (outW T j)⟩) := by
  intro m
  induction m with
  | zero => intro _; exact ⟨hρ0, fun y _ => rfl, fun j hj => absurd hj (by omega)⟩
  | succ m ih =>
    intro hm
    obtain ⟨i1, i2, i3⟩ := ih (by omega)
    set ρm := ((List.range m).map (fun j => CombItem.instOut 0 j (.var (outVar T j) 0 (outW T j)))).foldl
        (T.combStep μ kout) ρ0 with hρm
    have hstab : T.kidIns ρm μ 0 = T.kidIns ρ0 μ 0 := by
      refine kidIns_stable T inst hinst μ ρm ρ0 (fun a ha x hx => i2 x (fun j hj hjx => ?_))
      apply hreads a ha x hx
      rw [← hjx]
      exact Array.mem_toList_iff.2 (by
        have : outVar T j = T.outputs[j]'(by omega) := by
          simp [outVar, Array.getD_eq_getD_getElem?, show j < T.outputs.size by omega]
        rw [this]; exact Array.getElem_mem _)
    have hstep : T.combStep μ kout ρm (CombItem.instOut 0 m (.var (outVar T m) 0 (outW T m))) =
        ρm.modify (outVar T m) (fun v => v.insert 0
          (((kout 0 (T.kidIns ρ0 μ 0)).getD m default).get (outW T m))) := by
      simp [Module.combStep, LVal.loc, Loc.writeEnv, LVal.width, hstab]
    rw [List.range_succ, List.map_append, List.foldl_append]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    rw [← hρm, hstep]
    refine ⟨?_, ?_, ?_⟩
    · have := T.combStep_envOK μ kout (CombItem.instOut 0 m (.var (outVar T m) 0 (outW T m))) ρm i1
      rwa [hstep] at this
    · intro y hy
      rw [modify_getD _ _ _ _ (Val.insert_default _ _), if_neg (hy m (by omega))]
      exact i2 y (fun j hj => hy j (by omega))
    · intro j hj
      rw [modify_getD _ _ _ _ (Val.insert_default _ _)]
      by_cases hjm : j = m
      · subst hjm
        rw [if_pos rfl, insert_zero_eq _ _ (by rw [envOK_w_all T ρm i1])]
      · rw [if_neg (fun h => hjm (hdist _ _ (by omega) (by omega) h.symm))]
        exact i3 j (by omega)

theorem shell_cycle (C T : Module) (h : ShellShape C T) (s : FState) (hmem : s.mems = #[])
    (i : Array Val) (kout : Nat → Array Val → Array Val) :
    T.envOK (T.cycleEnv kout s i) ∧ T.kidIns (T.cycleEnv kout s i) s.mems 0 = shellIn T i ∧
    ∀ j, j < C.outputs.size → (T.cycleEnv kout s i).getD (outVar T j) default =
      ⟨outW T j, ((kout 0 (shellIn T i)).getD j default).get (outW T j)⟩ := by
  obtain ⟨inst, hinsts, hmod, hmems, hseq, hvars, hsz, hcomb, hw, hdist, hreads⟩ := h
  have hinst0 : T.insts[0]? = some inst := by rw [hinsts]; rfl
  have hns : ∀ d ∈ T.vars, d.isState = false := fun d hd => (hvars d hd).1
  have hρ0 : T.envOK (T.start s i) := T.start_envOK s i
  have hx : T.kidIns (T.start s i) s.mems 0 = shellIn T i := by
    unfold shellIn; rw [start_const T hns T.zeroState s, hmem]
  have hcf := comb_fold T inst hinst0 C.outputs.size hsz hdist hreads s.mems kout (T.start s i) hρ0
    C.outputs.size le_rfl
  have hce : T.cycleEnv kout s i = ((List.range C.outputs.size).map (fun j => CombItem.instOut 0 j
      (.var (outVar T j) 0 (outW T j)))).foldl (T.combStep s.mems kout) (T.start s i) := by
    unfold Module.cycleEnv Module.evalComb
    rw [← Array.foldl_toList, hcomb]
  rw [hce]
  obtain ⟨c1, c2, c3⟩ := hcf
  refine ⟨c1, ?_, ?_⟩
  · rw [← hx]
    refine kidIns_stable T inst hinst0 _ _ _ (fun a ha y hy => c2 y (fun j hj hjy => ?_))
    apply hreads a ha y hy
    rw [← hjy]
    exact Array.mem_toList_iff.2 (by
      have : outVar T j = T.outputs[j]'(by omega) := by
        simp [outVar, Array.getD_eq_getD_getElem?, show j < T.outputs.size by omega]
      rw [this]; exact Array.getElem_mem _)
  · intro j hj
    rw [c3 j hj, hx]

theorem zeroState_ok (T : Module) (hv : ∀ d ∈ T.vars, d.isState = false ∧ d.init = none)
    (hm : T.mems = #[]) : T.okState T.zeroState = true := by
  rw [okState_iff]
  refine ⟨by simp [Module.zeroState], fun i hi => ?_, by simp [Module.zeroState, hm], fun k hk => by simp [hm] at hk⟩
  have hd := hv (T.vars.getD i default) (by
    rw [Array.getD_of_lt' _ _ _ hi]; exact Array.getElem_mem _)
  have hz : T.zeroState.regs.getD i default = Val.zero (T.vars.getD i default).width := by
    have h1 : i < T.zeroState.regs.size := by simpa [Module.zeroState] using hi
    rw [Array.getD_of_lt' _ _ _ h1]
    simp only [Module.zeroState, Array.getElem_map]
    rw [← Array.getD_of_lt' _ _ _ hi, hd.1]
    simp
  rw [hz]
  unfold VOK
  rw [hd.1, hd.2]
  simp [VB.Val.zero]
  exact beq_self_eq_true' _

theorem shell_equiv (C T : Module) (h : ShellShape C T) :
    Mealy.Equiv (T.den fun _ => C.flatDen) (C.flatDen.pre (shellIn T)) := by
  have h' := h
  obtain ⟨inst, hinsts, hmod, hmems, hseq, hvars, hsz, hcomb, hw, hdist, hreads⟩ := h'
  have h0 : 0 < T.insts.size := by rw [hinsts]; simp
  have hns : ∀ d ∈ T.vars, d.isState = false := fun d hd => (hvars d hd).1
  have hk : ∀ (s : FState × ((k : Fin T.insts.size) → C.flatDen.S)) (y : Array Val),
      T.koutOf (fun _ => C.flatDen) s.2 0 y = C.flatDen.out (s.2 ⟨0, h0⟩) y := by
    intro s y; simp [Module.koutOf, h0]
  refine ⟨fun s c => s.2 ⟨0, h0⟩ = c ∧ s.1.mems = #[], ?_, ?_, ?_⟩
  · rintro s c ⟨hc, hmem⟩ i
    subst hc
    obtain ⟨e1, e2, e3⟩ := shell_cycle C T h s.1 hmem i (T.koutOf (fun _ => C.flatDen) s.2)
    refine ⟨?_, ?_, ?_⟩
    · show T.readOuts _ = C.readOuts (C.cycleEnv (fun _ _ => #[]) (s.2 ⟨0, h0⟩) (shellIn T i))
      have hC : C.envOK (C.cycleEnv (fun _ _ => #[]) (s.2 ⟨0, h0⟩) (shellIn T i)) :=
        C.evalComb_envOK _ _ _ (C.start_envOK _ _)
      unfold Module.readOuts
      apply Array.ext
      · simp [hsz]
      · intro j h1 h2
        have hj : j < C.outputs.size := by simpa using h2
        simp only [Array.getElem_map]
        have hj' : j < T.outputs.size := by omega
        have ho : outVar T j = T.outputs[j] := by
          simp [outVar, Array.getD_eq_getD_getElem?, hj']
        rw [← ho, e3 j hj, hk]
        have : (C.flatDen.out (s.2 ⟨0, h0⟩) (shellIn T i)) =
            C.readOuts (C.cycleEnv (fun _ _ => #[]) (s.2 ⟨0, h0⟩) (shellIn T i)) := rfl
        rw [this]
        unfold Module.readOuts
        have hco : C.outputs.getD j 0 = C.outputs[j] := by
          simp [Array.getD_eq_getD_getElem?, hj]
        rw [Array.getD_of_lt' _ _ _ (by simpa using hj)]
        simp only [Array.getElem_map]
        apply val_eta
        rw [envOK_w_all C _ hC, ← hco, ← hw j hj]
    · show C.flatDen.next (s.2 ⟨0, h0⟩) (T.kidIns _ s.1.mems 0) = _
      rw [e2]; rfl
    · show (T.nextF _ s.1).mems = #[]
      unfold Module.nextF Module.seqNext
      rw [hseq]
      simpa using hmem
  · intro s hs
    refine ⟨s.2 ⟨0, h0⟩, hs.2 ⟨0, h0⟩, rfl, ?_⟩
    have := (okState_iff _ _).1 hs.1
    have h3 := this.2.2.1
    rw [hmems] at h3
    exact Array.eq_empty_of_size_eq_zero h3
  · intro c hc
    exact ⟨(T.zeroState, fun _ => c), ⟨zeroState_ok T hvars hmems, fun _ => hc⟩, rfl, by simp [Module.zeroState, hmems]⟩

theorem design_den_shell (C T : Module) (h : ShellShape C T) :
    (VB.Design.mk #[C, T]).den 1 T = T.den (fun _ => C.flatDen) := by
  obtain ⟨inst, hinsts, hmod, -⟩ := h
  have hf : (VB.Design.mk #[C, T]).find? C.name = some C := by
    simp [VB.Design.find?, Array.find?]
  have hsz : T.insts.size = 1 := by rw [hinsts]; rfl
  have hk : ∀ k : Fin T.insts.size, (T.insts[k]).module = C.name := by
    intro k
    have h0 : k.val = 0 := by have := k.isLt; omega
    have e : T.insts[k.val]? = some inst := by rw [h0, hinsts]; rfl
    have e2 : T.insts[k] = inst := Option.some.inj ((Array.getElem?_eq_getElem k.isLt).symm.trans e)
    rw [e2, hmod]
  simp only [VB.Design.den]
  congr 1
  funext k
  rw [hk k, hf]

/-- **The emitted top.** For a supported schedule, a passing `hoistCheck` and a shell of the
    expected shape, the emitted top module (the shell around `lowerShared d n`, as the design
    `⟨#[core, shell]⟩` printed by `Emit.toSV`) is the rule design, with its inputs mapped by
    `shellIn shell`: the core's `clk`, `rst` and user inputs from the shell's clock, reset and
    port inputs (the convention is checked by `shellPortsb` at emit time). -/
theorem emittedTop_correct {S : Sig} (d : Design S) (moduleName : String) (T : Module)
    (hs : Lower.Sched.supported d.sched = true)
    (hc : hoistCheck (Lower.lowerFast d moduleName) (lowerShared d moduleName) = true)
    (hT : shellShapeb (lowerShared d moduleName) T = true) :
    VB.Mealy.Equiv ((VB.Design.mk #[lowerShared d moduleName, T]).den 1 T)
      ((Lower.ruleMachine d).pre (shellIn T)) := by
  have hsh := shellShapeb_sound hT
  rw [design_den_shell _ _ hsh]
  exact (shell_equiv _ _ hsh).trans (Mealy.Equiv.pre _ (lowerShared_correct d moduleName hs hc))

/-- **The emitted top, simplified.** `Emit.emit` prints the shell around `optCore d (lowerShared d n)`,
    the shared core after the verified simplification (`VB.optimize_equiv`: constants and copies
    folded, dead wires dropped, small single-use wires inlined, wires renamed). For a supported
    schedule, a passing `hoistCheck` and a shell of the expected shape it is still the rule design,
    with its inputs mapped by `shellIn shell`. -/
theorem emittedTopOpt_correct {S : Sig} (d : Design S) (moduleName : String) (T : Module)
    (hs : Lower.Sched.supported d.sched = true)
    (hc : hoistCheck (Lower.lowerFast d moduleName) (lowerShared d moduleName) = true)
    (hT : shellShapeb (optCore d (lowerShared d moduleName)) T = true) :
    VB.Mealy.Equiv ((VB.Design.mk #[optCore d (lowerShared d moduleName), T]).den 1 T)
      ((Lower.ruleMachine d).pre (shellIn T)) := by
  have hsh := shellShapeb_sound hT
  rw [design_den_shell _ _ hsh]
  exact (shell_equiv _ _ hsh).trans (Mealy.Equiv.pre _
    ((VB.optimize_equiv _ _ _ _ _ _).trans (lowerShared_correct d moduleName hs hc)))

end Emit
end XBlue
