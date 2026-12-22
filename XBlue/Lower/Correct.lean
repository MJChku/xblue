-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import XBlue.Lower.Fold
import XBlue.Lower.Init

/-!
# L4: the lowering is correct

`lower_correct : Mealy.Equiv (lower d moduleName).flatDen (ruleMachine d)` for
every design whose schedule is `Sched.supported`. The bisimulation is
`StateRel`; the cycle analysis (`cycle_spec`) runs the three phases of a
cycle of the lowered module (wire defaults, binds, outputs) and its clocked
statements (flops, then write ports).
-/

namespace XBlue
namespace Lower

open VB (VarId MemId CombItem Stmt LVal VarDecl MemDecl Val)

variable {S : Sig}

/-! ## Small facts -/

theorem writesIf_arrs (c : Bool) (pre : State S) (inp : Env S.inps) (ws : List (Write S))
    (t : State S) : (writesIf c pre inp ws t).arrs = t.arrs := by
  induction ws generalizing t with
  | nil => rfl
  | cons wr ws ih =>
    simp only [writesIf]
    rw [ih]
    cases wr.dst <;> rfl

theorem Sched.run_arrs : ∀ (sc : Sched S) (inp : Env S.inps) (s : State S), (sc.run inp s).arrs = s.arrs
  | .skip, _, _ => rfl
  | .rule _ a, inp, s => by
    simp only [Sched.run, Action.step]
    exact writesIf_arrs _ _ _ _ _
  | .seq a b, inp, s => by
    simp only [Sched.run]; rw [Sched.run_arrs b, Sched.run_arrs a]
  | .par a b, inp, s => by
    simp only [Sched.run, State.select]
    exact Sched.run_arrs a inp s

theorem Mem.cases_append {R T : List Nat} {w : Nat} (x : Mem (R ++ T) w) :
    (∃ m : Mem R w, x = Mem.inl m) ∨ ∃ m : Mem T w, x = Mem.inr R m := by
  induction R with
  | nil => exact Or.inr ⟨x, rfl⟩
  | cons r R ih =>
    cases x with
    | here => exact Or.inl ⟨.here, rfl⟩
    | there y =>
      rcases ih y with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact Or.inl ⟨.there m, rfl⟩
      · exact Or.inr ⟨m, rfl⟩

theorem baseVar_lt (S : Sig) (p : Nat) : (baseVar S p : Nat) < (outBase S : Nat) := by
  unfold baseVar outBase regId inpId initId
  split_ifs
  all_goals refine Nat.lt_of_lt_of_le ?_ (Nat.le_refl _)
  all_goals omega

/-- The scalar signals of the netlist inputs. -/
theorem base_scalar_cases {w : Nat} (x : Mem (Base S) w) (h : clsBase S x.idx = none) :
    (∃ m : Mem S.regs w, x = Mem.inl m) ∨ (∃ m : Mem S.inps w, x = Mem.inr S.regs (Mem.inl m)) ∨
    ∃ m : Mem S.wires w, x = Mem.inr S.regs (Mem.inr S.inps (Mem.inl m)) := by
  rcases Mem.cases_append x with ⟨m, rfl⟩ | ⟨y, rfl⟩
  · exact Or.inl ⟨m, rfl⟩
  · rcases Mem.cases_append y with ⟨m, rfl⟩ | ⟨z, rfl⟩
    · exact Or.inr (Or.inl ⟨m, rfl⟩)
    · rcases Mem.cases_append z with ⟨m, rfl⟩ | ⟨u, rfl⟩
      · exact Or.inr (Or.inr ⟨m, rfl⟩)
      · exfalso
        have hl := Mem.idx_lt u
        simp only [List.length_map] at hl
        simp only [clsBase, Mem.idx_inr] at h
        rw [if_neg (by omega)] at h
        have : S.arrs[S.regs.length + (S.inps.length + (S.wires.length + u.idx)) -
          (S.regs.length + (S.inps.length + S.wires.length))]? = some S.arrs[u.idx] := by
          have e : S.regs.length + (S.inps.length + (S.wires.length + u.idx)) -
            (S.regs.length + (S.inps.length + S.wires.length)) = u.idx := by omega
          rw [e]; exact List.getElem?_eq_getElem hl
        rw [this] at h
        simp at h

/-- Block values of the netlist inputs, read through the lowered variables. -/
theorem base_hv (d : Design S) (ρ : VB.Env) (regs : Env S.regs) (inp : Env S.inps)
    (wires : Env S.wires) (arrs : Arrays S.arrs)
    (hreg : ∀ w (m : Mem S.regs w), evVar ρ (regId S m.idx) w = regs.get m)
    (hinp : ∀ w (m : Mem S.inps w), evVar ρ (inpId S m.idx) w = inp.get m)
    (hwire : ∀ w (m : Mem S.wires w), evVar ρ (initId S m.idx) w = wires.get m) :
    ∀ w (x : Mem (Base S) w), clsBase S x.idx = none →
      (ρ.getD (baseVar S x.idx) (Val.zero w)).get w =
        (regs.append (inp.append (wires.append (arrs.reindex arrayWidth)))).get x := by
  intro w x hx
  rcases base_scalar_cases x hx with ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hl := Mem.idx_lt m
    simp only [Mem.idx_inl, baseVar, if_pos hl, HList.get_append_inl]
    exact hreg w m
  · have hl := Mem.idx_lt m
    simp only [Mem.idx_inr, Mem.idx_inl, baseVar, HList.get_append_inr, HList.get_append_inl]
    rw [if_neg (by omega), if_pos (by omega)]
    have e : S.regs.length + m.idx - S.regs.length = m.idx := by omega
    rw [e]; exact hinp w m
  · have hl := Mem.idx_lt m
    simp only [Mem.idx_inr, Mem.idx_inl, baseVar, HList.get_append_inr, HList.get_append_inl]
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have e : S.regs.length + (S.inps.length + m.idx) - S.regs.length - S.inps.length = m.idx := by omega
    rw [e]; exact hwire w m

theorem baseMem_arr (S : Sig) (j : Nat) :
    baseMem S (S.regs.length + (S.inps.length + (S.wires.length + j))) = j := by
  show (_ : Nat) - _ = j
  omega

/-- The array signals of the netlist inputs, read through the lowered memories. -/
theorem base_hm (μ : VB.Mems) (regs : Env S.regs) (inp : Env S.inps)
    (wires : Env S.wires) (arrs : Arrays S.arrs) (hμ : MemRel arrs μ) :
    ∀ aw dw mw (x : Mem (Base S) mw) (i : BitVec aw), clsBase S x.idx = some dw →
      ((μ.getD (baseMem S x.idx) #[]).getD i.toNat (Val.zero dw)).get dw =
        Memory.readVal (dw := dw) ((regs.append (inp.append (wires.append
          (arrs.reindex arrayWidth)))).get x) i := by
  intro aw dw mw x i hx
  rcases Mem.cases_append x with ⟨m, rfl⟩ | ⟨y, rfl⟩
  · have hl := Mem.idx_lt m
    simp only [clsBase, Mem.idx_inl] at hx
    rw [if_pos (by omega)] at hx
    simp at hx
  · rcases Mem.cases_append y with ⟨m, rfl⟩ | ⟨z, rfl⟩
    · have hl := Mem.idx_lt m
      simp only [clsBase, Mem.idx_inl, Mem.idx_inr] at hx
      rw [if_pos (by omega)] at hx
      simp at hx
    · rcases Mem.cases_append z with ⟨m, rfl⟩ | ⟨u, rfl⟩
      · have hl := Mem.idx_lt m
        simp only [clsBase, Mem.idx_inl, Mem.idx_inr] at hx
        rw [if_pos (by omega)] at hx
        simp at hx
      · revert hx i
        refine Mem.mapIndex_cases (xs := S.arrs) arrayWidth
          (fun mw u => ∀ (i : BitVec aw), clsBase S (Mem.inr S.regs (Mem.inr S.inps
            (Mem.inr S.wires u))).idx = some dw →
            ((μ.getD (baseMem S (Mem.inr S.regs (Mem.inr S.inps (Mem.inr S.wires u))).idx) #[]).getD
              i.toNat (Val.zero dw)).get dw =
            Memory.readVal (dw := dw) ((regs.append (inp.append (wires.append
              (arrs.reindex arrayWidth)))).get
              (Mem.inr S.regs (Mem.inr S.inps (Mem.inr S.wires u)))) i) ?_ mw u
        intro shape m i hx
        simp only [Mem.idx_inr, Mem.idx_mapIndex, clsBase] at hx ⊢
        have hl := Mem.idx_lt m
        rw [if_neg (by omega)] at hx
        have e : S.regs.length + (S.inps.length + (S.wires.length + m.idx)) -
            (S.regs.length + (S.inps.length + S.wires.length)) = m.idx := by omega
        rw [e, Mem.getElem?_idx] at hx
        simp only [Option.map_some, Option.some.injEq] at hx
        subst hx
        rw [baseMem_arr]
        simp only [HList.get_append_inr, HList.get_reindex]
        rw [hμ shape m i.toNat]
        simp [Memory.readVal]

theorem envOK_getD_w (m : VB.Module) (ρ : VB.Env) (h : m.envOK ρ) (x : Nat) (hx : x < ρ.size) :
    (ρ.getD x default).w = (m.vars.getD x default).width := by
  rw [VB.Array.getD_of_lt' _ _ _ hx]
  have := h.2 x hx
  rw [this, VB.Module.vars_getElem!_eq]

theorem getD_get_default (ρ : VB.Env) (x w : Nat) :
    (ρ.getD x (Val.zero w)).get w = (ρ.getD x default).get w := VB.getD_zero_get ρ x w

theorem evVar_eq (ρ : VB.Env) (x w : Nat) : evVar ρ x w = (ρ.getD x default).get w :=
  VB.getD_zero_get ρ x w

/-! ## The items as assignments of whole variables -/

def defaultAItems (d : Design S) : List AItem :=
  (indices S.wires).map fun e => ⟨initId S e.2.idx, e.1, .const (d.wireInit.get e.2)⟩

theorem defaultItems_eq (d : Design S) : defaultItems d = (defaultAItems d).map AItem.item := by
  simp [defaultItems, defaultAItems, AItem.item, List.map_map]

theorem defaultAItems_o (d : Design S) :
    (defaultAItems d).map AItem.o = (List.range S.wires.length).map (initId S) := by
  simp only [defaultAItems, List.map_map]
  rw [← indices_idx S.wires, List.map_map]
  rfl

theorem initId_inj {a b : Nat} (h : initId S a = initId S b) : a = b := Nat.add_left_cancel h

theorem outId_inj {a b : Nat} (h : outId S a = outId S b) : a = b := Nat.add_left_cancel h

theorem defaultAItems_nodup (d : Design S) : ((defaultAItems d).map AItem.o).Nodup := by
  rw [defaultAItems_o]
  exact List.Nodup.map (fun a b h => initId_inj h) (List.nodup_range)

def outAItems (d : Design S) {Γ : List Nat} (vid : ∀ w, Mem Γ w → Nat)
    (wires : HList (Mem Γ) S.wires) : List AItem :=
  d.outputs.zipIdx.map fun e => ⟨outId S e.2, e.1.1, .var (vid e.1.1 (wires.get e.1.2)) e.1.1⟩

theorem outputItems_eq (d : Design S) {Γ : List Nat} (vid : ∀ w, Mem Γ w → Nat)
    (wires : HList (Mem Γ) S.wires) : outputItems d vid wires = (outAItems d vid wires).map AItem.item := by
  simp [outputItems, outAItems, AItem.item, List.map_map]

theorem outAItems_o (d : Design S) {Γ : List Nat} (vid : ∀ w, Mem Γ w → Nat)
    (wires : HList (Mem Γ) S.wires) :
    (outAItems d vid wires).map AItem.o = (List.range d.outputs.length).map (outId S) := by
  simp only [outAItems, List.map_map]
  have := List.zipIdx_map_snd 0 d.outputs
  rw [List.range_eq_range']
  rw [← this, List.map_map]
  rfl

theorem outAItems_nodup (d : Design S) {Γ : List Nat} (vid : ∀ w, Mem Γ w → Nat)
    (wires : HList (Mem Γ) S.wires) : ((outAItems d vid wires).map AItem.o).Nodup := by
  rw [outAItems_o]
  exact List.Nodup.map (fun a b h => outId_inj h) (List.nodup_range)

theorem mem_outAItems (d : Design S) {Γ : List Nat} (vid : ∀ w, Mem Γ w → Nat)
    (wires : HList (Mem Γ) S.wires) (a : AItem) (ha : a ∈ outAItems d vid wires) :
    ∃ (j : Nat) (hj : j < d.outputs.length), a = ⟨outId S j, (d.outputs[j]).1,
      .var (vid (d.outputs[j]).1 (wires.get (d.outputs[j]).2)) (d.outputs[j]).1⟩ := by
  simp only [outAItems, List.mem_map] at ha
  obtain ⟨⟨e, j⟩, hmem, rfl⟩ := ha
  rw [List.mem_iff_getElem?] at hmem
  obtain ⟨n, hn⟩ := hmem
  rw [List.getElem?_zipIdx] at hn
  simp only [Option.map_eq_some_iff] at hn
  obtain ⟨e', he', heq⟩ := hn
  have hlt : n < d.outputs.length := by
    by_contra hh
    rw [List.getElem?_eq_none (by omega)] at he'
    cases he'
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, hj⟩ := heq
  rw [List.getElem?_eq_getElem hlt] at he'
  cases he'
  exact ⟨n, hlt, by simp [← hj]⟩

/-! ## The start environment of a cycle -/

section start

variable (d : Design S) (name : String) (B : Body) (s : VB.FState) (t : RuleState S)
  (i : Array Val)

theorem start_regs (hregS : ∀ w (m : Mem S.regs w),
      (s.regs.getD (regId S m.idx) (Val.zero w)).get w = t.regs.get m)
    (w : Nat) (m : Mem S.regs w) :
    evVar ((assemble d name B).start s i) (regId S m.idx) w = t.regs.get m := by
  have hl := Mem.idx_lt m
  have hsz := vars_size d name B
  have hin := assemble_inputs_size d name B
  have hy : regId S m.idx < (assemble d name B).vars.size := by
    rw [hsz]; exact lt_nat (by simp only [regId]; omega)
  rw [evVar_eq, start_getD _ s i (fun j hj => assemble_inputs_getElem! d name B j (by omega))
    (by rw [hin, hsz]; omega) _ hy]
  rw [if_neg (by rw [hin]; exact Nat.not_lt.2 (by simp only [regId]; omega))]
  have hv := vars_reg d name B m
  have : (assemble d name B).startBase s = (assemble d name B).restrict s.regs := rfl
  rw [this, (assemble d name B).restrict_getD _ _ hy, if_pos hv.2.1, hv.1]
  rw [Val.get_self]
  exact hregS w m

theorem start_inps (w : Nat) (m : Mem S.inps w) :
    evVar ((assemble d name B).start s i) (inpId S m.idx) w = (decodeInputs S i).get m := by
  have hl := Mem.idx_lt m
  have hsz := vars_size d name B
  have hin := assemble_inputs_size d name B
  have hy : inpId S m.idx < (assemble d name B).vars.size := by
    rw [hsz]; exact lt_nat (by simp only [inpId]; omega)
  rw [evVar_eq, start_getD _ s i (fun j hj => assemble_inputs_getElem! d name B j (by omega))
    (by rw [hin, hsz]; omega) _ hy]
  rw [if_pos (by rw [hin]; exact lt_nat (by simp only [inpId]; omega))]
  have hv := vars_inp d name B m
  rw [hv.1, Val.get_self]
  simp only [decodeInputs, HList.get_map, HList.get_mems, inpId]

theorem start_rst :
    (evVar ((assemble d name B).start s i) rstId 1).getLsbD 0 = resetOf i := by
  have hsz := vars_size d name B
  have hin := assemble_inputs_size d name B
  have hy : rstId < (assemble d name B).vars.size := by
    rw [hsz]; exact lt_nat (by simp only [rstId]; omega)
  rw [evVar_eq, start_getD _ s i (fun j hj => assemble_inputs_getElem! d name B j (by omega))
    (by rw [hin, hsz]; omega) _ hy]
  rw [if_pos (by rw [hin]; exact lt_nat (by simp only [rstId]; omega))]
  have hv := vars_clk d name B rstId (by simp [rstId])
  rw [hv.1, Val.get_self]
  rfl

end start

/-! ## The combinational part of a cycle -/

theorem envOK_fold (M : VB.Module) (μ : VB.Mems) (kout : Nat → Array Val → Array Val)
    (l : List CombItem) (ρ : VB.Env) (h : M.envOK ρ) : M.envOK (l.foldl (M.combStep μ kout) ρ) :=
  VB.List.foldl_inv (fun ρ => M.envOK ρ) _ l ρ h (fun it _ b hb => M.combStep_envOK μ kout it b hb)

theorem outAItems_avoid (d : Design S) {Γ : List Nat} (vid : ∀ w, Mem Γ w → Nat)
    (wires : HList (Mem Γ) S.wires) (y : Nat) (hy : AvoidOut d y) :
    y ∉ (outAItems d vid wires).map AItem.o := by
  rw [outAItems_o]
  intro hmem
  simp only [List.mem_map, List.mem_range] at hmem
  obtain ⟨j, hj, rfl⟩ := hmem
  exact hy ⟨le_nat (by simp only [outId]; omega), lt_nat (by simp only [outId, tempId]; omega)⟩

theorem cycle_spec (d : Design S) (name : String) (h : Sched.supported d.sched = true)
    (s : VB.FState) (t : RuleState S) (hR : StateRel d name s t) (i : Array Val) :
    (lower d name).envOK ((lower d name).cycleEnv (fun _ _ => #[]) s i) ∧
    ∃ (Γ' : List Nat) (vid' : ∀ w, Mem Γ' w → Nat) (vals' : Env Γ')
      (regs' : HList (Mem Γ') S.regs) (wires' : HList (Mem Γ') S.wires)
      (arrs' : HList (fun s => Mem Γ' (arrayWidth s)) S.arrs) (arrw' : AWs Γ' S.arrs),
      d.cycle (decodeInputs S i) t.regs t.arrs =
        ⟨regs'.map (fun x => vals'.get x), wires'.map (fun x => vals'.get x),
          arrs'.map (fun x => vals'.get x),
          HList.map2 (fun ps f => AW.applyAll vals' ps f) arrw' (arrs'.map fun x => vals'.get x)⟩ ∧
      (body d).seq = finalStmts d vid' regs' arrw' ∧
      (∀ w (x : Mem S.regs w),
        evVar ((lower d name).cycleEnv (fun _ _ => #[]) s i) (vid' w (regs'.get x)) w =
          vals'.get (regs'.get x)) ∧
      (∀ w (x : Mem S.wires w),
        evVar ((lower d name).cycleEnv (fun _ _ => #[]) s i) (vid' w (wires'.get x)) w =
          vals'.get (wires'.get x)) ∧
      (∀ sh (x : Mem S.arrs sh),
        PortsRep vid' vals' ((lower d name).cycleEnv (fun _ _ => #[]) s i) (arrw'.get x)) ∧
      arrs'.map (fun x => vals'.get x) = t.arrs ∧
      (lower d name).readOuts ((lower d name).cycleEnv (fun _ _ => #[]) s i) =
        (d.outputs.map fun e =>
          (⟨e.1, (d.cycle (decodeInputs S i) t.regs t.arrs).wires.get e.2⟩ : Val)).toArray ∧
      (evVar ((lower d name).cycleEnv (fun _ _ => #[]) s i) rstId 1).getLsbD 0 = resetOf i := by
  obtain ⟨hokS, hregS, hmemS⟩ := hR
  rw [lower_eq] at hokS ⊢
  have hsz := vars_size d name (body d)
  have hin := assemble_inputs_size d name (body d)
  have hinputs : ∀ j < (assemble d name (body d)).inputs.size,
      (assemble d name (body d)).inputs[j]! = j := fun j hj =>
    assemble_inputs_getElem! d name (body d) j (by omega)
  have hreg0 := start_regs d name (body d) s t i hregS
  have hinp0 := start_inps d name (body d) s i
  have hrst0 := start_rst d name (body d) s i
  have hcomb : ∀ (kout : Nat → Array Val → Array Val),
      (assemble d name (body d)).cycleEnv kout s i =
        (body d).outs.foldl ((assemble d name (body d)).combStep s.mems kout)
          ((body d).binds.foldl ((assemble d name (body d)).combStep s.mems kout)
            ((defaultItems d).foldl ((assemble d name (body d)).combStep s.mems kout)
              ((assemble d name (body d)).start s i))) := by
    intro kout
    unfold VB.Module.cycleEnv VB.Module.evalComb
    rw [← Array.foldl_toList, assemble_comb, List.foldl_append, List.foldl_append]
  rw [hcomb]
  set M := assemble d name (body d) with hM
  set kout : Nat → Array Val → Array Val := fun _ _ => #[] with hkout
  set ρ0 := M.start s i with hρ0
  have hρ0ok : M.envOK ρ0 := VB.Module.start_envOK M s i
  -- the wire defaults
  have hdef := fold_assign M s.mems kout (defaultAItems d) ρ0 (defaultAItems_nodup d)
    (by
      intro a ha
      simp only [defaultAItems, List.mem_map] at ha
      obtain ⟨e, he, rfl⟩ := ha
      have hl := Mem.idx_lt e.2
      have hv := vars_init d name (body d) e.2
      refine ⟨?_, ?_⟩
      · rw [hρ0ok.1, hsz]; exact lt_nat (by simp only [initId]; omega)
      · rw [envOK_getD_w M ρ0 hρ0ok _ (by rw [hρ0ok.1, hsz]; exact lt_nat (by simp only [initId]; omega))]
        exact hv.1)
    (by intro a ha x hx; simp only [defaultAItems, List.mem_map] at ha
        obtain ⟨e, he, rfl⟩ := ha
        simp [VB.Expr.reads] at hx)
  rw [← defaultItems_eq] at hdef
  set ρ1 := (defaultItems d).foldl (M.combStep s.mems kout) ρ0 with hρ1
  have hρ1ok : M.envOK ρ1 := envOK_fold M _ _ _ _ hρ0ok
  obtain ⟨hd1, hd2, hd3⟩ := hdef
  have hreg1 : ∀ w (m : Mem S.regs w), evVar ρ1 (regId S m.idx) w = t.regs.get m := by
    intro w m'
    have hl := Mem.idx_lt m'
    rw [evVar_eq, hd2, ← evVar_eq, hreg0]
    rw [defaultAItems_o]
    intro hmem
    simp only [List.mem_map, List.mem_range] at hmem
    obtain ⟨j, hj, hjj⟩ := hmem
    simp only [initId, regId] at hjj
    omega
  have hinp1 : ∀ w (m : Mem S.inps w), evVar ρ1 (inpId S m.idx) w = (decodeInputs S i).get m := by
    intro w m'
    have hl := Mem.idx_lt m'
    rw [evVar_eq, hd2, ← evVar_eq, hinp0]
    rw [defaultAItems_o]
    intro hmem
    simp only [List.mem_map, List.mem_range] at hmem
    obtain ⟨j, hj, hjj⟩ := hmem
    simp only [initId, inpId] at hjj
    omega
  have hwire1 : ∀ w (m : Mem S.wires w), evVar ρ1 (initId S m.idx) w = d.wireInit.get m := by
    intro w m'
    have hmem : (⟨w, m'⟩ : Σ w, Mem S.wires w) ∈ indices S.wires :=
      List.mem_of_getElem? (indices_getElem? m')
    have := hd3 ⟨initId S m'.idx, w, .const (d.wireInit.get m')⟩
      (by simp only [defaultAItems, List.mem_map]; exact ⟨⟨w, m'⟩, hmem, rfl⟩)
    rw [evVar_eq]
    simp only [VB.Expr.eval] at this
    rw [this, Val.get_self]
  have hv := base_hv d ρ1 t.regs (decodeInputs S i) d.wireInit t.arrs hreg1 hinp1 hwire1
  have hm := base_hm s.mems t.regs (decodeInputs S i) d.wireInit t.arrs hmemS
  have hvid : ∀ w (x : Mem (Base S) w), clsBase S x.idx = none →
      baseVar S x.idx < tempId d 0 ∧ AvoidOut d (baseVar S x.idx) := by
    intro w x _
    have this := lt_nat (baseVar_lt S x.idx)
    refine ⟨lt_nat (by simp only [tempId]; omega), fun hh => ?_⟩
    have h2 := hh.1
    exact absurd this (Nat.not_lt.2 h2)
  have htemps : ∀ j (hj : j < (body d).temps.length),
      tempId d (0 + j) < ρ1.size ∧ (ρ1.getD (tempId d (0 + j)) default).w = (body d).temps[j] := by
    intro j hj
    have e0 : 0 + j = j := Nat.zero_add j
    rw [e0]
    have hlt : tempId d j < ρ1.size := by
      rw [hρ1ok.1, hsz]; exact lt_nat (by simp only [tempId, outBase]; omega)
    exact ⟨hlt, by rw [envOK_getD_w M ρ1 hρ1ok _ hlt]; exact (vars_temp d name (body d) j hj).1⟩
  obtain ⟨Γ', vid', vals', regs', wires', arrs', arrw', e1, e2, e3, r1, r2, r3, sz2, fr2⟩ :=
    blockBody_binds d M s.mems kout (compile d.sched) (clsBase S) (compile_good d.sched h)
      (fun _ x => baseVar S x.idx) (fun _ x => baseMem S x.idx) 0
      (t.regs.append ((decodeInputs S i).append (d.wireInit.append (t.arrs.reindex arrayWidth))))
      ρ1 hv hm hvid htemps
  set ρ2 := (body d).binds.foldl (M.combStep s.mems kout) ρ1 with hρ2
  have hρ2ok : M.envOK ρ2 := envOK_fold M _ _ _ _ hρ1ok
  have hitems : (body d).outs = (outAItems d vid' wires').map AItem.item := by
    rw [e3, outputItems_eq]
  rw [hitems]
  have hout := fold_assign M s.mems kout (outAItems d vid' wires') ρ2 (outAItems_nodup d vid' wires')
    (by
      intro a ha
      obtain ⟨j, hj, rfl⟩ := mem_outAItems d vid' wires' a ha
      have hlt : outId S j < ρ2.size := by
        rw [hρ2ok.1, hsz]; exact lt_nat (by simp only [outId, outBase]; omega)
      exact ⟨hlt, by rw [envOK_getD_w M ρ2 hρ2ok _ hlt]; exact (vars_out d name (body d) j hj).1⟩)
    (by
      intro a ha x hx
      obtain ⟨j, hj, rfl⟩ := mem_outAItems d vid' wires' a ha
      simp only [VB.Expr.reads, List.mem_singleton] at hx
      subst hx
      exact outAItems_avoid d vid' wires' _ (r2 _ _).2)
  obtain ⟨o1, o2, o3⟩ := hout
  set ρ3 := ((outAItems d vid' wires').map AItem.item).foldl (M.combStep s.mems kout) ρ2 with hρ3
  have hev : ∀ y w, AvoidOut d y → evVar ρ3 y w = evVar ρ2 y w := by
    intro y w hy
    rw [evVar_eq, evVar_eq, o2 y (outAItems_avoid d vid' wires' y hy)]
  have hcyc : d.cycle (decodeInputs S i) t.regs t.arrs =
      ⟨regs'.map (fun x => vals'.get x), wires'.map (fun x => vals'.get x),
        arrs'.map (fun x => vals'.get x),
        HList.map2 (fun ps f => AW.applyAll vals' ps f) arrw' (arrs'.map fun x => vals'.get x)⟩ :=
    (compile_correct d.sched t.regs (decodeInputs S i) d.wireInit t.arrs).symm.trans e1
  refine ⟨envOK_fold M _ _ _ _ hρ2ok, Γ', vid', vals', regs', wires', arrs', arrw', hcyc, e2,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w x
    rw [hev _ _ (r1 w x).2]; exact (r1 w x).1
  · intro w x
    rw [hev _ _ (r2 w x).2]; exact (r2 w x).1
  · intro sh x p hp
    obtain ⟨a1, a2, a3, a4⟩ := r3 sh x p hp
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hev _ _ a1.2]; exact a1.1
    · rw [hev _ _ a2.2]; exact a2.1
    · rw [hev _ _ a3.2]; exact a3.1
    · intro mk hmk
      rw [hev _ _ (a4 mk hmk).2]; exact (a4 mk hmk).1
  · have := congrArg State.arrs hcyc
    rw [Design.cycle, Sched.run_arrs] at this
    exact this.symm
  · have hout : M.outputs = ((List.range d.outputs.length).map (outId S)).toArray :=
      assemble_outputs d name (body d)
    unfold VB.Module.readOuts
    rw [hout, List.map_toArray]
    refine congrArg List.toArray (List.ext_getElem (by simp) ?_)
    intro j h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range]
    have hmem : (⟨outId S j, (d.outputs[j]).1, .var (vid' (d.outputs[j]).1 (wires'.get (d.outputs[j]).2))
        (d.outputs[j]).1⟩ : AItem) ∈ outAItems d vid' wires' := by
      simp only [outAItems, List.mem_map]
      refine ⟨(d.outputs[j], j), ?_, rfl⟩
      rw [List.mem_iff_getElem?]
      exact ⟨j, by simp [List.getElem?_zipIdx, List.getElem?_eq_getElem h1]⟩
    rw [o3 _ hmem]
    simp only [VB.Expr.eval, hcyc, HList.get_map]
    congr 1
    exact (r2 _ (d.outputs[j]).2).1
  · rw [evVar_eq, o2 _ (by
      rw [outAItems_o]; intro hmem
      simp only [List.mem_map, List.mem_range] at hmem
      obtain ⟨j, hj, hjj⟩ := hmem
      simp only [outId, outBase, rstId] at hjj
      omega), ← evVar_eq]
    rw [← hrst0]
    congr 1
    rw [evVar_eq, evVar_eq]
    have h1 := fr2 rstId (lt_nat (by simp only [tempId, outBase, rstId]; omega))
    have h2 := hd2 rstId (by
      rw [defaultAItems_o]; intro hmem
      simp only [List.mem_map, List.mem_range] at hmem
      obtain ⟨j, hj, hjj⟩ := hmem
      simp only [initId, rstId] at hjj
      omega)
    rw [h1, h2]

/-! ## The clocked statements -/

/-- Only nonblocking assignments. -/
def StmtNB : Stmt → Prop
  | .skip => True
  | .seq a b => StmtNB a ∧ StmtNB b
  | .ite _ t e => StmtNB t ∧ StmtNB e
  | .assign nb _ _ => nb = true

theorem exec_cur_NB (μ : VB.Mems) : ∀ (st : Stmt), StmtNB st → ∀ (ρ : VB.Env) (p : VB.Env × VB.Mems),
    (st.exec μ ρ p).1 = ρ
  | .skip, _, _, _ => rfl
  | .seq a b, h, ρ, p => by
    simp only [Stmt.exec]
    rw [exec_cur_NB μ b h.2, exec_cur_NB μ a h.1]
  | .ite c t e, h, ρ, p => by
    simp only [Stmt.exec]
    split
    · exact exec_cur_NB μ t h.1 ρ p
    · exact exec_cur_NB μ e h.2 ρ p
  | .assign nb lv e, h, ρ, p => by
    simp only [StmtNB] at h
    subst h
    rfl

theorem regStmt_NB (d : Design S) {w : Nat} (m : Mem S.regs w) (next : VarId) :
    StmtNB (regStmt d m next) := by
  simp [regStmt, StmtNB]

theorem portStmt_NB (shape : ArrayShape) (k : MemId) (en idx data : VarId) (mask : Option VarId) :
    StmtNB (portStmt shape k en idx data mask) := by
  cases mask with
  | none => simp [portStmt, StmtNB]
  | some mk =>
    simp only [portStmt]
    generalize List.range (Memory.maskWidth shape.2 shape.granule) = ls
    induction ls with
    | nil => simp [StmtNB]
    | cons l ls ih =>
      simp only [List.foldr_cons, StmtNB]
      exact ⟨by simp [laneStmt, StmtNB], ih⟩

theorem finalStmts_NB (d : Design S) {Γ : List Nat} (vid : ∀ w, Mem Γ w → Nat)
    (regs : HList (Mem Γ) S.regs) (arrw : AWs Γ S.arrs) :
    ∀ st ∈ finalStmts d vid regs arrw, StmtNB st := by
  intro st hst
  simp only [finalStmts, List.mem_append, List.mem_map, List.mem_flatMap] at hst
  rcases hst with ⟨e, _, rfl⟩ | ⟨e, _, hp⟩
  · exact regStmt_NB d _ _
  · obtain ⟨p, _, rfl⟩ := hp
    exact portStmt_NB _ _ _ _ _ _

theorem okState_shaped (d : Design S) (name : String) (B : Body) (s : VB.FState)
    (hokS : (assemble d name B).okState s = true) (arrs : Arrays S.arrs)
    (hmem : MemRel arrs s.mems) (shape : ArrayShape) (x : Mem S.arrs shape) (e : VB.Env) :
    Shaped shape x.idx (e, s.mems) (arrs.get x) := by
  unfold VB.Module.okState at hokS
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hokS
  obtain ⟨⟨_, hsz⟩, hall⟩ := hokS
  have hl := Mem.idx_lt x
  have hk : x.idx < (assemble d name B).mems.size := by
    rw [assemble_mems_size]; exact hl
  have h1 := hall x.idx hk
  rw [assemble_mems_getD d name B x] at h1
  simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true_iff_forall_mem, decide_eq_true_eq] at h1
  refine ⟨⟨h1.1, ?_, ?_⟩, ?_⟩
  · intro v hv; simpa using h1.2 v hv
  · intro j; exact hmem shape x j
  · rw [hsz, assemble_mems_size]; exact hl

theorem seqNext_eq (d : Design S) (name : String) (B : Body) (μ : VB.Mems) (ρ : VB.Env)
    (hB : ∀ st ∈ B.seq, StmtNB st) :
    (assemble d name B).seqNext ρ μ = B.seq.foldl (fun p st => (st.exec μ ρ p).2) (ρ, μ) := by
  have hseq := assemble_seq d name B
  unfold VB.Module.seqNext
  rw [hseq]
  have := exec_seqAll μ ρ B.seq (fun st hst p => exec_cur_NB μ st (hB st hst) ρ p) (ρ, μ)
  simp only [List.foldl_toArray', List.foldl_cons, List.foldl_nil, this]

theorem step_spec (d : Design S) (name : String) (h : Sched.supported d.sched = true)
    (s : VB.FState) (t : RuleState S) (hR : StateRel d name s t) (i : Array Val) :
    (lower d name).flatDen.out s i = (ruleMachine d).out t i ∧
    StateRel d name ((lower d name).flatDen.next s i) ((ruleMachine d).next t i) := by
  obtain ⟨henv, Γ', vid', vals', regs', wires', arrs', arrw', hcyc, hseq, hregs, hwires, hports,
    harrs, hout, hrst⟩ := cycle_spec d name h s t hR i
  have hR' := hR
  obtain ⟨hokS, hregS, hmemS⟩ := hR
  refine ⟨hout, ?_⟩
  have hB : ∀ st ∈ (body d).seq, StmtNB st := by rw [hseq]; exact finalStmts_NB d vid' regs' arrw'
  have hQ := seqNext_eq d name (body d) s.mems ((lower d name).cycleEnv (fun _ _ => #[]) s i) hB
  rw [hseq] at hQ
  set ρ := (lower d name).cycleEnv (fun _ _ => #[]) s i with hρ
  have hnext : (lower d name).flatDen.next s i =
      ⟨(lower d name).restrict
          ((finalStmts d vid' regs' arrw').foldl (fun p st => (st.exec s.mems ρ p).2) (ρ, s.mems)).1,
        ((finalStmts d vid' regs' arrw').foldl (fun p st => (st.exec s.mems ρ p).2) (ρ, s.mems)).2⟩ := by
    show (assemble d name (body d)).nextF ρ s = _
    unfold VB.Module.nextF
    rw [hQ]
    rfl
  have hfold : (finalStmts d vid' regs' arrw').foldl (fun p st => (st.exec s.mems ρ p).2) (ρ, s.mems) =
      (indices S.arrs).foldl (fun q e => ((arrw'.get e.2).map (fun p => portStmt e.1 e.2.idx
        (vid' _ p.en) (vid' _ p.idx) (vid' _ p.data) (p.mask.map (vid' _)))).foldl
          (fun q' st => (st.exec s.mems ρ q').2) q)
        ((indices S.regs).foldl (flopStep d ρ (fun w m => vid' w (regs'.get m))) (ρ, s.mems)) := by
    unfold finalStmts
    rw [List.foldl_append, List.foldl_map, flops_exec_eq d s.mems ρ (fun w m => vid' w (regs'.get m)),
      List.foldl_flatMap]
  rw [hfold] at hnext
  have hsz' : (lower d name).vars.size = 2 + S.inps.length + S.regs.length + S.wires.length +
      d.outputs.length + (body d).temps.length := vars_size d name (body d)
  have hflops := flops_fold d ρ (fun w m => vid' w (regs'.get m)) (indices S.regs) (ρ, s.mems)
    (by rw [indices_idx]; exact List.nodup_range)
    (by
      intro e he
      have hl := Mem.idx_lt e.2
      have hv := vars_reg d name (body d) e.2
      have hlt : regId S e.2.idx < ρ.size := by
        rw [henv.1, hsz']; exact lt_nat (by simp only [regId]; omega)
      exact ⟨hlt, by rw [envOK_getD_w _ ρ henv _ hlt]; exact hv.1⟩)
  obtain ⟨f1, f2, f3, f4⟩ := hflops
  set p1 := (indices S.regs).foldl (flopStep d ρ (fun w m => vid' w (regs'.get m))) (ρ, s.mems)
    with hp1
  have hports' := ports_all vid' vals' ρ s.mems arrw' t.arrs hports (indices S.arrs) [] p1
    (by rw [indices_idx]; exact List.nodup_range) (by simp)
    (by
      intro sh x
      simp only [List.not_mem_nil, if_false]
      have := okState_shaped d name (body d) s hokS t.arrs hmemS sh x p1.1
      have e : (p1.1, s.mems) = p1 := Prod.ext rfl f2.symm
      rw [e] at this
      exact this)
  obtain ⟨q1, q2⟩ := hports'
  set Q := (indices S.arrs).foldl (fun q e => ((arrw'.get e.2).map (fun p => portStmt e.1 e.2.idx
        (vid' _ p.en) (vid' _ p.idx) (vid' _ p.data) (p.mask.map (vid' _)))).foldl
          (fun q' st => (st.exec s.mems ρ q').2) q) p1 with hQdef
  rw [hnext]
  have hcyc' : (ruleMachine d).next t i = ⟨if resetOf i then d.reset else
      (d.cycle (decodeInputs S i) t.regs t.arrs).regs,
      (d.cycle (decodeInputs S i) t.regs t.arrs).next⟩ := rfl
  rw [hcyc']
  refine ⟨?_, ?_, ?_⟩
  · have := VB.Module.okState_next (lower d name) s i hokS
      (fun x hx => assemble_vars_init d name (body d) x hx)
    rw [hnext] at this
    exact this
  · intro w m'
    have hl := Mem.idx_lt m'
    have hv := vars_reg d name (body d) m'
    have hv1 : ((lower d name).vars.getD (regId S m'.idx) default).isState = true := hv.2.1
    have hv2 : ((lower d name).vars.getD (regId S m'.idx) default).width = w := hv.1
    have hy : regId S m'.idx < (lower d name).vars.size := by
      rw [hsz']; exact lt_nat (by simp only [regId]; omega)
    have hmem : (⟨w, m'⟩ : Σ w, Mem S.regs w) ∈ indices S.regs :=
      List.mem_of_getElem? (indices_getElem? m')
    have hf := f4 ⟨w, m'⟩ hmem
    simp only [] at hf ⊢
    rw [getD_get_default, (lower d name).restrict_getD _ _ hy, if_pos hv1, hv2, Val.get_self,
      q1, getD_get_default, hf, Val.get_self, hrst]
    by_cases hr : resetOf i = true
    · simp [hr]
    · have hr' : resetOf i = false := by simpa using hr
      simp only [hr', Bool.false_eq_true, if_false]
      rw [hregs w m', hcyc, HList.get_map]
  · intro sh m' j
    have hmem : m'.idx ∈ ([] : List Nat) ++ (indices S.arrs).map (fun e => e.2.idx) := by
      rw [List.nil_append, indices_idx, List.mem_range]; exact Mem.idx_lt m'
    have hq := (q2 sh m')
    rw [if_pos hmem] at hq
    have hw := hq.packed.word j
    simp only [] at hw ⊢
    rw [hw, hcyc]
    simp only [HList.get_map2]
    rw [harrs]

/-- **L4.** The lowering is correct: the lowered module is equivalent, as a Mealy
    machine on its ports, to the rule design. -/
theorem lower_correct {S : Sig} (d : Design S) (moduleName : String)
    (h : Sched.supported d.sched = true) :
    VB.Mealy.Equiv (lower d moduleName).flatDen (ruleMachine d) := by
  refine ⟨StateRel d moduleName, fun s t hR i => step_spec d moduleName h s t hR i, ?_, ?_⟩
  · intro s hs
    obtain ⟨t, ht⟩ := state_to_rule d moduleName s hs
    exact ⟨t, trivial, ht⟩
  · intro t _
    exact ⟨stateOf d moduleName t, okState_stateOf d moduleName t, rule_to_state d moduleName t⟩

end Lower
end XBlue
