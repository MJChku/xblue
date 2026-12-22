-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import XBlue.Lower.Fold

/-!
# Initial states of the lowering

Every state of the lowered module (of the right shape) stands for a rule
state (`state_to_rule`) and conversely (`rule_to_state`); both directions
are needed to relate the machines' initial states.
-/

namespace XBlue
namespace Lower

open VB (VarId MemId CombItem Stmt LVal VarDecl MemDecl Val)

variable {S : Sig}

/-! ## Values of environments by position -/

/-- Entry `n` of a list of values, as a `VB` value. -/
def envVal : {ws : List Nat} → Env ws → Nat → Val
  | _, .nil, _ => default
  | w :: _, .cons x _, 0 => ⟨w, x⟩
  | _ :: _, .cons _ xs, n + 1 => envVal xs n

theorem envVal_get {ws : List Nat} {w : Nat} (e : Env ws) (m : Mem ws w) :
    envVal e m.idx = ⟨w, e.get m⟩ := by
  induction m with
  | here => cases e; rfl
  | there m ih => cases e with | cons x xs => exact ih xs

/-- Entry `n` of a list of packed arrays, as a `VB` value. -/
def arrVal : {ws : List ArrayShape} → Arrays ws → Nat → Val
  | _, .nil, _ => default
  | sh :: _, .cons x _, 0 => ⟨arrayWidth sh, x⟩
  | _ :: _, .cons _ xs, n + 1 => arrVal xs n

theorem arrVal_get {ws : List ArrayShape} {sh : ArrayShape} (e : Arrays ws) (m : Mem ws sh) :
    arrVal e m.idx = ⟨arrayWidth sh, e.get m⟩ := by
  induction m with
  | here => cases e; rfl
  | there m ih => cases e with | cons x xs => exact ih xs

/-! ## From a rule state to a lowered state -/

/-- The lowered state standing for a rule state. -/
def stateOf (d : Design S) (name : String) (t : RuleState S) : VB.FState where
  regs := (lower d name).vars.mapIdx fun k dcl =>
    if dcl.isState then ⟨dcl.width, (envVal t.regs (k - (2 + S.inps.length))).get dcl.width⟩
    else Val.zero dcl.width
  mems := (lower d name).mems.mapIdx fun k dcl =>
    (Array.range dcl.depth).map fun j =>
      ⟨dcl.width, (arrVal t.arrs k).bv.extractLsb' (j * dcl.width) dcl.width⟩

theorem stateOf_regs_getD (d : Design S) (name : String) (t : RuleState S) (k : Nat)
    (hk : k < (lower d name).vars.size) :
    (stateOf d name t).regs.getD k default =
      if ((lower d name).vars.getD k default).isState then
        ⟨((lower d name).vars.getD k default).width,
          (envVal t.regs (k - (2 + S.inps.length))).get ((lower d name).vars.getD k default).width⟩
      else Val.zero ((lower d name).vars.getD k default).width := by
  have h1 : k < (stateOf d name t).regs.size := by simpa [stateOf] using hk
  rw [VB.Array.getD_of_lt' _ _ _ h1, VB.Array.getD_of_lt' _ _ _ hk]
  simp [stateOf]

theorem stateOf_mems_getD' (d : Design S) (name : String) (t : RuleState S) (k : Nat)
    (hk : k < (lower d name).mems.size) :
    (stateOf d name t).mems.getD k #[] =
      (Array.range ((lower d name).mems.getD k default).depth).map fun j =>
        (⟨((lower d name).mems.getD k default).width, (arrVal t.arrs k).bv.extractLsb'
          (j * ((lower d name).mems.getD k default).width)
          ((lower d name).mems.getD k default).width⟩ : Val) := by
  have h1 : k < (stateOf d name t).mems.size := by simpa [stateOf] using hk
  rw [VB.Array.getD_of_lt' _ _ _ h1, VB.Array.getD_of_lt' _ _ _ hk]
  simp [stateOf]

theorem stateOf_mems_getD (d : Design S) (name : String) (t : RuleState S) {sh : ArrayShape}
    (m : Mem S.arrs sh) :
    (stateOf d name t).mems.getD m.idx #[] =
      (Array.range sh.depth).map fun j =>
        (⟨sh.2, (arrVal t.arrs m.idx).bv.extractLsb' (j * sh.2) sh.2⟩ : Val) := by
  have hk : m.idx < (lower d name).mems.size := by
    rw [lower_eq, assemble_mems_size]; exact Mem.idx_lt m
  have hd : (lower d name).mems.getD m.idx default =
      { name := d.arrNames.get m, width := sh.2, depth := sh.depth } := assemble_mems_getD d name _ m
  rw [stateOf_mems_getD' d name t _ hk, hd]

theorem getD_map_range {α : Type} (n : Nat) (f : Nat → α) (j : Nat) (z : α) (hj : j < n) :
    ((Array.range n).map f).getD j z = f j := by
  rw [VB.Array.getD_of_lt' _ _ _ (by simpa using hj)]
  simp

theorem getD_map_range_ge {α : Type} (n : Nat) (f : Nat → α) (j : Nat) (z : α) (hj : ¬ j < n) :
    ((Array.range n).map f).getD j z = z := by
  rw [VB.Array.getD_of_ge _ _ _ (by simpa using hj)]

/-- Words past the end of a packed array read as 0. -/
theorem extractLsb'_of_ge {w : Nat} (x : BitVec w) (lo n : Nat) (h : w ≤ lo) :
    x.extractLsb' lo n = 0#n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb']
  simp only [hi, decide_true, Bool.true_and, BitVec.getLsbD_zero]
  exact BitVec.getLsbD_of_ge x _ (by omega)

theorem okState_stateOf (d : Design S) (name : String) (t : RuleState S) :
    (lower d name).okState (stateOf d name t) = true := by
  unfold VB.Module.okState
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨by simp [stateOf], fun k hk => ?_⟩, by simp [stateOf]⟩, fun k hk => ?_⟩
  · rw [stateOf_regs_getD d name t k hk]
    have hin : ((lower d name).vars.getD k default).init = none := by
      rw [lower_eq] at hk ⊢
      exact assemble_vars_init d name (body d) _ (by
        rw [VB.Array.getD_of_lt' _ _ _ hk]; exact Array.getElem_mem _)
    generalize ((lower d name).vars.getD k default) = dcl at hin ⊢
    rw [hin]
    cases hst : dcl.isState <;> simp [hst, VB.Val.zero] <;> exact beq_self_eq_true' _
  · rw [stateOf_mems_getD' d name t k hk]
    generalize ((lower d name).mems.getD k default) = dcl
    refine ⟨by simp, ?_⟩
    rw [Array.all_eq_true_iff_forall_mem]
    intro v hv
    simp only [Array.mem_map, Array.mem_range] at hv
    obtain ⟨j, _, rfl⟩ := hv
    exact beq_self_eq_true' _

theorem rule_to_state (d : Design S) (name : String) (t : RuleState S) :
    StateRel d name (stateOf d name t) t := by
  refine ⟨?_, ?_, ?_⟩
  · exact okState_stateOf d name t
  · intro w m'
    have hl := Mem.idx_lt m'
    have hv := vars_reg d name (body d) m'
    have hv1 : ((lower d name).vars.getD (regId S m'.idx) default).isState = true := hv.2.1
    have hv2 : ((lower d name).vars.getD (regId S m'.idx) default).width = w := hv.1
    have hy : regId S m'.idx < (lower d name).vars.size := by
      rw [lower_eq, vars_size]; exact lt_nat (by simp only [regId]; omega)
    rw [VB.getD_zero_get, stateOf_regs_getD d name t _ hy, if_pos hv1, hv2, Val.get_self]
    have e : regId S m'.idx - (2 + S.inps.length) = m'.idx := Nat.add_sub_cancel_left _ _
    rw [e, envVal_get]
    simp [Val.get]
  · intro sh m' j
    rw [stateOf_mems_getD d name t m']
    by_cases hj : j < sh.depth
    · rw [getD_map_range _ _ _ _ hj, arrVal_get]
      simp [Val.get]
    · rw [getD_map_range_ge _ _ _ _ hj]
      have h2 : sh.depth * sh.2 ≤ j * sh.2 := Nat.mul_le_mul_right _ (by omega)
      rw [extractLsb'_of_ge _ _ _ h2]
      simp [VB.Val.zero, VB.Val.get]

/-! ## From a lowered state to a rule state -/

/-- The environment whose entry `m` is `f (off + m.idx)` read at the entry's width. -/
def envOfFn (f : Nat → Val) : Nat → (ws : List Nat) → Env ws
  | _, [] => .nil
  | off, w :: ws => .cons ((f off).get w) (envOfFn f (off + 1) ws)

theorem envOfFn_get (f : Nat → Val) {ws : List Nat} {w : Nat} (m : Mem ws w) :
    ∀ off, (envOfFn f off ws).get m = (f (off + m.idx)).get w := by
  induction m with
  | here => intro off; rfl
  | there m ih =>
    intro off
    show (envOfFn f (off + 1) _).get m = _
    rw [ih (off + 1)]
    simp only [Mem.idx]
    congr 2
    omega

/-- A packed array with the given words (zero past the end). -/
theorem pack (depth dw : Nat) (f : Nat → BitVec dw) (hf : ∀ i, depth ≤ i → f i = 0#dw) :
    ∃ p : BitVec (depth * dw), ∀ i, p.extractLsb' (i * dw) dw = f i := by
  let bs : List Bool := (List.range (depth * dw)).map (fun t => (f (t / dw)).getLsbD (t % dw))
  have hlen : bs.length = depth * dw := by simp [bs]
  refine ⟨(BitVec.ofBoolListLE bs).cast hlen, fun i => ?_⟩
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hdw : 0 < dw := by omega
  rw [BitVec.getLsbD_extractLsb']
  simp only [hj, decide_true, Bool.true_and, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  have hdiv : (i * dw + j) / dw = i := by
    rw [Nat.mul_comm, Nat.mul_add_div hdw, Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod : (i * dw + j) % dw = j := by
    rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hj
  by_cases hi : i < depth
  · have hlt : i * dw + j < depth * dw := by
      have : (i + 1) * dw ≤ depth * dw := Nat.mul_le_mul_right _ hi
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    simp [bs, List.getD_eq_getElem?_getD, hlt, hdiv, hmod]
  · have hge : depth * dw ≤ i * dw + j := by
      have : depth * dw ≤ i * dw := Nat.mul_le_mul_right _ (by omega)
      omega
    have : bs.getD (i * dw + j) false = false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [this, hf i (by omega)]
    simp

theorem exists_arrs (μ : VB.Mems) : ∀ (ws : List ArrayShape) (off : Nat),
    (∀ sh (m : Mem ws sh), (μ.getD (off + m.idx) #[]).size = sh.depth) →
    ∃ arrs : Arrays ws, ∀ sh (m : Mem ws sh) (j : Nat),
      ((μ.getD (off + m.idx) #[]).getD j (Val.zero sh.2)).get sh.2 =
        (arrs.get m).extractLsb' (j * sh.2) sh.2
  | [], off, _ => ⟨.nil, fun sh m => nomatch m⟩
  | sh :: ws, off, h => by
    obtain ⟨p, hp⟩ := pack sh.depth sh.2 (fun j => ((μ.getD off #[]).getD j (Val.zero sh.2)).get sh.2)
      (by
        intro j hj
        have := h sh .here
        simp only [Mem.idx, Nat.add_zero] at this
        rw [VB.Array.getD_of_ge _ _ _ (by omega)]
        simp [VB.Val.zero, VB.Val.get])
    obtain ⟨tl, htl⟩ := exists_arrs μ ws (off + 1) (by
      intro sh' m'
      have := h sh' (.there m')
      simp only [Mem.idx] at this
      rw [show off + 1 + m'.idx = off + (m'.idx + 1) by omega]
      exact this)
    refine ⟨.cons p tl, fun sh' m j => ?_⟩
    cases m with
    | here =>
      simp only [Mem.idx, Nat.add_zero, HList.get]
      exact (hp j).symm
    | there m' =>
      simp only [Mem.idx, HList.get]
      rw [show off + (m'.idx + 1) = off + 1 + m'.idx by omega]
      exact htl sh' m' j

theorem okState_mem (d : Design S) (name : String) (B : Body) (s : VB.FState)
    (hokS : (assemble d name B).okState s = true) (sh : ArrayShape) (x : Mem S.arrs sh) :
    (s.mems.getD x.idx #[]).size = sh.depth := by
  unfold VB.Module.okState at hokS
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hokS
  obtain ⟨⟨_, hsz⟩, hall⟩ := hokS
  have hk : x.idx < (assemble d name B).mems.size := by
    rw [assemble_mems_size]; exact Mem.idx_lt x
  have h1 := hall x.idx hk
  rw [assemble_mems_getD d name B x] at h1
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  exact h1.1

theorem state_to_rule (d : Design S) (name : String) (s : VB.FState)
    (hokS : (lower d name).okState s = true) : ∃ t : RuleState S, StateRel d name s t := by
  obtain ⟨arrs, harrs⟩ := exists_arrs s.mems S.arrs 0
    (by intro sh m; simpa using okState_mem d name (body d) s hokS sh m)
  refine ⟨⟨envOfFn (fun n => s.regs.getD n default) (2 + S.inps.length) S.regs, arrs⟩,
    hokS, ?_, ?_⟩
  · intro w m
    show (s.regs.getD (regId S m.idx) (Val.zero w)).get w = _
    simp only []
    rw [envOfFn_get, VB.getD_zero_get]
    rfl
  · intro sh m j
    simpa using harrs sh m j

end Lower
end XBlue
