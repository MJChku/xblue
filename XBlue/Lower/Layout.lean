-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import XBlue.Lower.Binds
import VB.Proof.OutDeps

/-!
# The layout of a lowered module

Facts about `Lower.lower`: its variables, memories, ports and combinational
items, read off position by position from the typed indices of the signature.
-/

namespace XBlue
namespace Lower

open VB (VarId MemId CombItem Stmt LVal VarDecl MemDecl Val)

/-! ## `indices` -/

theorem entries_map {ι : Type} {f g : ι → Type} (k : ∀ {w}, f w → g w) {ws : List ι}
    (h : HList f ws) :
    entries (h.map k) = (entries h).map (fun e => ⟨e.1, k e.2⟩) := by
  induction h with
  | nil => rfl
  | cons x xs ih => simp only [HList.map, entries, ih, List.map_cons]

theorem indices_cons {ι : Type} (w : ι) (ws : List ι) :
    indices (w :: ws) = ⟨w, Mem.here⟩ :: (indices ws).map (fun e => ⟨e.1, Mem.there e.2⟩) := by
  simp only [indices, HList.mems, entries, entries_map]

theorem indices_length {ι : Type} (ws : List ι) : (indices ws).length = ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [indices_cons, ih]

theorem indices_getElem? {ι : Type} {ws : List ι} {w : ι} (m : Mem ws w) :
    (indices ws)[m.idx]? = some ⟨w, m⟩ := by
  induction m with
  | here => simp [indices_cons, Mem.idx]
  | there m ih => simp [indices_cons, Mem.idx, ih]

theorem indices_idx {ι : Type} (ws : List ι) :
    (indices ws).map (fun e => e.2.idx) = List.range ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [indices_cons, List.length_cons, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Mem.idx]
    refine congrArg _ ?_
    rw [← ih, List.map_map]
    rfl

theorem Mem.width_eq {ι : Type} {ws : List ι} {w w' : ι} (m : Mem ws w) (m' : Mem ws w')
    (h : m.idx = m'.idx) : w = w' := by
  have h1 := Mem.getElem?_idx m
  have h2 := Mem.getElem?_idx m'
  rw [h] at h1
  rw [h1] at h2
  exact Option.some.inj h2

theorem Mem.eq_of_idx {ι : Type} {ws : List ι} {w : ι} (m m' : Mem ws w) (h : m.idx = m'.idx) :
    m = m' := by
  induction m with
  | here => cases m' with
    | here => rfl
    | there m' => simp [Mem.idx] at h
  | there m ih => cases m' with
    | here => simp [Mem.idx] at h
    | there m' => exact congrArg _ (ih m' (by simpa [Mem.idx] using h))

theorem lt_nat {a b : Nat} (h : a < b) : a < b := h

theorem le_nat {a b : Nat} (h : a ≤ b) : a ≤ b := h

variable {S : Sig}

/-- The printed block of the lowering. -/
abbrev body (d : Design S) : Body :=
  blockBody d (fun _ m => baseVar S m.idx) (fun _ m => baseMem S m.idx) 0 (compile d.sched)

theorem lower_eq (d : Design S) (name : String) : lower d name = assemble d name (body d) := rfl

/-! ## Variables -/

section assembled

variable (d : Design S) (moduleName : String) (b : Body)

theorem assemble_vars_toList :
    (assemble d moduleName b).vars.toList =
      [({ name := "clk", width := 1 } : VarDecl), { name := "rst", width := 1 }] ++
      (indices S.inps).map (fun e => ({ name := d.inpNames.get e.2, width := e.1 } : VarDecl)) ++
      (indices S.regs).map (fun e =>
        ({ name := d.regNames.get e.2, width := e.1, isState := true } : VarDecl)) ++
      (indices S.wires).map (fun e =>
        ({ name := Names.initName (d.wireNames.get e.2), width := e.1 } : VarDecl)) ++
      d.outputs.map (fun e => ({ name := d.wireNames.get e.2, width := e.1 } : VarDecl)) ++
      b.temps.zipIdx.map (fun e => ({ name := Names.tempName e.2, width := e.1 } : VarDecl)) := by
  simp [assemble]

theorem getElem?_seg {α : Type} (A X Q : List α) (j : Nat) (hj : j < X.length) :
    (A ++ (X ++ Q))[A.length + j]? = X[j]? := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left hj]

theorem assemble_vars_getElem? (n : Nat) :
    (assemble d moduleName b).vars[n]? =
      (([({ name := "clk", width := 1 } : VarDecl), { name := "rst", width := 1 }] ++
      ((indices S.inps).map (fun e => ({ name := d.inpNames.get e.2, width := e.1 } : VarDecl)) ++
      ((indices S.regs).map (fun e =>
        ({ name := d.regNames.get e.2, width := e.1, isState := true } : VarDecl)) ++
      ((indices S.wires).map (fun e =>
        ({ name := Names.initName (d.wireNames.get e.2), width := e.1 } : VarDecl)) ++
      (d.outputs.map (fun e => ({ name := d.wireNames.get e.2, width := e.1 } : VarDecl)) ++
      b.temps.zipIdx.map (fun e => ({ name := Names.tempName e.2, width := e.1 } : VarDecl))))))) )[n]? := by
  rw [← Array.getElem?_toList, assemble_vars_toList]
  simp only [List.append_assoc]

end assembled

theorem six_inp {α : Type} (C I Z : List α) (j : Nat) (hj : j < I.length) :
    (C ++ (I ++ Z))[C.length + j]? = I[j]? := getElem?_seg C I Z j hj

theorem six_reg {α : Type} (C I R Z : List α) (j : Nat) (hj : j < R.length) :
    (C ++ (I ++ (R ++ Z)))[C.length + I.length + j]? = R[j]? := by
  have e : C ++ (I ++ (R ++ Z)) = (C ++ I) ++ (R ++ Z) := by simp
  rw [e, ← List.length_append, getElem?_seg _ _ _ _ hj]

theorem six_init {α : Type} (C I R W Z : List α) (j : Nat) (hj : j < W.length) :
    (C ++ (I ++ (R ++ (W ++ Z))))[C.length + I.length + R.length + j]? = W[j]? := by
  have e : C ++ (I ++ (R ++ (W ++ Z))) = (C ++ I ++ R) ++ (W ++ Z) := by simp
  rw [e]
  have : C.length + I.length + R.length = (C ++ I ++ R).length := by simp; omega
  rw [this, getElem?_seg _ _ _ _ hj]

theorem six_out {α : Type} (C I R W O Z : List α) (j : Nat) (hj : j < O.length) :
    (C ++ (I ++ (R ++ (W ++ (O ++ Z)))))[C.length + I.length + R.length + W.length + j]? = O[j]? := by
  have e : C ++ (I ++ (R ++ (W ++ (O ++ Z)))) = (C ++ I ++ R ++ W) ++ (O ++ Z) := by simp
  rw [e]
  have : C.length + I.length + R.length + W.length = (C ++ I ++ R ++ W).length := by simp; omega
  rw [this, getElem?_seg _ _ _ _ hj]

theorem six_temp {α : Type} (C I R W O T : List α) (j : Nat) (hj : j < T.length) :
    (C ++ (I ++ (R ++ (W ++ (O ++ T)))))[C.length + I.length + R.length + W.length + O.length + j]?
      = T[j]? := by
  have e : C ++ (I ++ (R ++ (W ++ (O ++ T)))) = (C ++ I ++ R ++ W ++ O) ++ (T ++ []) := by simp
  rw [e]
  have : C.length + I.length + R.length + W.length + O.length = (C ++ I ++ R ++ W ++ O).length := by
    simp; omega
  rw [this, getElem?_seg _ _ _ _ hj]

section assembled2

variable (d : Design S) (moduleName : String) (b : Body)

theorem vars_reg {w : Nat} (m : Mem S.regs w) :
    ((assemble d moduleName b).vars.getD (regId S m.idx) default).width = w ∧
    ((assemble d moduleName b).vars.getD (regId S m.idx) default).isState = true ∧
    ((assemble d moduleName b).vars.getD (regId S m.idx) default).init = none := by
  rw [Array.getD_eq_getD_getElem?, assemble_vars_getElem?]
  have h : regId S m.idx = 2 + (S.inps.length) + m.idx := by simp [regId]
  have h2 : regId S m.idx = [({ name := "clk", width := 1 } : VarDecl), { name := "rst", width := 1 }].length +
      ((indices S.inps).map (fun e => ({ name := d.inpNames.get e.2, width := e.1 } : VarDecl))).length
        + m.idx := by
    simp [indices_length, regId]
  rw [h2, six_reg _ _ _ _ _ (by simp [indices_length, Mem.idx_lt])]
  rw [List.getElem?_map, indices_getElem?]
  simp

theorem vars_inp {w : Nat} (m : Mem S.inps w) :
    ((assemble d moduleName b).vars.getD (inpId S m.idx) default).width = w ∧
    ((assemble d moduleName b).vars.getD (inpId S m.idx) default).isState = false := by
  rw [Array.getD_eq_getD_getElem?, assemble_vars_getElem?]
  have h2 : inpId S m.idx = [({ name := "clk", width := 1 } : VarDecl), { name := "rst", width := 1 }].length +
        m.idx := by
    simp [inpId]
  rw [h2, six_inp _ _ _ _ (by simp [indices_length, Mem.idx_lt])]
  rw [List.getElem?_map, indices_getElem?]
  simp

theorem vars_init {w : Nat} (m : Mem S.wires w) :
    ((assemble d moduleName b).vars.getD (initId S m.idx) default).width = w ∧
    ((assemble d moduleName b).vars.getD (initId S m.idx) default).isState = false := by
  rw [Array.getD_eq_getD_getElem?, assemble_vars_getElem?]
  have h2 : initId S m.idx = [({ name := "clk", width := 1 } : VarDecl), { name := "rst", width := 1 }].length +
      ((indices S.inps).map (fun e => ({ name := d.inpNames.get e.2, width := e.1 } : VarDecl))).length +
      ((indices S.regs).map (fun e =>
        ({ name := d.regNames.get e.2, width := e.1, isState := true } : VarDecl))).length
        + m.idx := by
    simp [indices_length, initId]
  rw [h2, six_init _ _ _ _ _ _ (by simp [indices_length, Mem.idx_lt])]
  rw [List.getElem?_map, indices_getElem?]
  simp

theorem vars_out (j : Nat) (hj : j < d.outputs.length) :
    ((assemble d moduleName b).vars.getD (outId S j) default).width = (d.outputs[j]).1 ∧
    ((assemble d moduleName b).vars.getD (outId S j) default).isState = false := by
  rw [Array.getD_eq_getD_getElem?, assemble_vars_getElem?]
  have h2 : outId S j = [({ name := "clk", width := 1 } : VarDecl), { name := "rst", width := 1 }].length +
      ((indices S.inps).map (fun e => ({ name := d.inpNames.get e.2, width := e.1 } : VarDecl))).length +
      ((indices S.regs).map (fun e =>
        ({ name := d.regNames.get e.2, width := e.1, isState := true } : VarDecl))).length +
      ((indices S.wires).map (fun e =>
        ({ name := Names.initName (d.wireNames.get e.2), width := e.1 } : VarDecl))).length
        + j := by
    simp [indices_length, outId, outBase]
  rw [h2, six_out _ _ _ _ _ _ _ (by simpa using hj)]
  simp [hj]

theorem vars_temp (j : Nat) (hj : j < b.temps.length) :
    ((assemble d moduleName b).vars.getD (tempId d j) default).width = b.temps[j] ∧
    ((assemble d moduleName b).vars.getD (tempId d j) default).isState = false := by
  rw [Array.getD_eq_getD_getElem?, assemble_vars_getElem?]
  have h2 : tempId d j = [({ name := "clk", width := 1 } : VarDecl), { name := "rst", width := 1 }].length +
      ((indices S.inps).map (fun e => ({ name := d.inpNames.get e.2, width := e.1 } : VarDecl))).length +
      ((indices S.regs).map (fun e =>
        ({ name := d.regNames.get e.2, width := e.1, isState := true } : VarDecl))).length +
      ((indices S.wires).map (fun e =>
        ({ name := Names.initName (d.wireNames.get e.2), width := e.1 } : VarDecl))).length +
      (d.outputs.map (fun e => ({ name := d.wireNames.get e.2, width := e.1 } : VarDecl))).length
        + j := by
    simp [indices_length, tempId, outBase]
  rw [h2, six_temp _ _ _ _ _ _ _ (by simpa using hj)]
  simp [hj]

theorem vars_clk (n : Nat) (hn : n < 2) :
    ((assemble d moduleName b).vars.getD n default).width = 1 ∧
    ((assemble d moduleName b).vars.getD n default).isState = false := by
  rw [Array.getD_eq_getD_getElem?, assemble_vars_getElem?]
  match n, hn with
  | 0, _ => simp
  | 1, _ => simp

theorem vars_size : (assemble d moduleName b).vars.size =
    2 + S.inps.length + S.regs.length + S.wires.length + d.outputs.length + b.temps.length := by
  rw [← Array.length_toList, assemble_vars_toList]
  simp [indices_length]; omega

end assembled2

/-! ## The start environment -/

theorem start_getD (m : VB.Module) (s : VB.FState) (inp : Array Val)
    (hin : ∀ j < m.inputs.size, m.inputs[j]! = j) (hsz : m.inputs.size ≤ m.vars.size) :
    ∀ y, y < m.vars.size → (m.start s inp).getD y default =
      if y < m.inputs.size then
        ⟨(m.vars.getD y default).width, (inp.getD y (Val.zero (m.vars.getD y default).width)).get
          (m.vars.getD y default).width⟩
      else (m.startBase s).getD y default := by
  have key : ∀ n, n ≤ m.inputs.size →
      ((List.range n).foldl (fun ρ j =>
        ρ.set! (m.inputs[j]!) ⟨(m.vars.getD (m.inputs[j]!) default).width,
          (inp.getD j (Val.zero (m.vars.getD (m.inputs[j]!) default).width)).get
            (m.vars.getD (m.inputs[j]!) default).width⟩) (m.startBase s)).size = m.vars.size ∧
      ∀ y, y < m.vars.size → ((List.range n).foldl (fun ρ j =>
        ρ.set! (m.inputs[j]!) ⟨(m.vars.getD (m.inputs[j]!) default).width,
          (inp.getD j (Val.zero (m.vars.getD (m.inputs[j]!) default).width)).get
            (m.vars.getD (m.inputs[j]!) default).width⟩) (m.startBase s)).getD y default =
        if y < n then
          ⟨(m.vars.getD y default).width, (inp.getD y (Val.zero (m.vars.getD y default).width)).get
            (m.vars.getD y default).width⟩
        else (m.startBase s).getD y default := by
    intro n
    induction n with
    | zero => intro _; exact ⟨by simp [VB.Module.startBase], fun y hy => by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hnin := hin n (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hnin]
      refine ⟨by rw [Array.size_set!, ih1], fun y hy => ?_⟩
      rw [VB.Array.getD_set!' _ _ _ _ _ (by rw [ih1]; omega)]
      by_cases hyn : n = y
      · subst hyn; simp
      · rw [if_neg hyn, ih2 y hy]
        by_cases h : y < n
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]
  intro y hy
  exact (key m.inputs.size le_rfl).2 y hy

/-! ## Ports, memories, items -/

section assembled3

variable (d : Design S) (moduleName : String) (b : Body)

theorem assemble_inputs_size : (assemble d moduleName b).inputs.size = 2 + S.inps.length := by
  simp [assemble]; omega

theorem assemble_inputs_getElem! (j : Nat) (hj : j < 2 + S.inps.length) :
    (assemble d moduleName b).inputs[j]! = j := by
  have : (assemble d moduleName b).inputs = ((clkId :: rstId :: (List.range S.inps.length).map (inpId S))).toArray := by
    simp [assemble]
  rw [this]
  match j with
  | 0 => rfl
  | 1 => rfl
  | j + 2 =>
    have h : j < S.inps.length := by omega
    simp [h, inpId]
    exact Nat.add_comm 2 j

theorem assemble_outputs : (assemble d moduleName b).outputs =
    ((List.range d.outputs.length).map (outId S)).toArray := by
  simp [assemble]

theorem assemble_mems_getD {shape : ArrayShape} (m : Mem S.arrs shape) :
    (assemble d moduleName b).mems.getD m.idx default =
      { name := d.arrNames.get m, width := shape.2, depth := shape.depth } := by
  have : (assemble d moduleName b).mems = ((indices S.arrs).map fun e =>
      ({ name := d.arrNames.get e.2, width := e.1.2, depth := e.1.depth } : MemDecl)).toArray := by
    simp [assemble]
  rw [this, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, indices_getElem?]
  rfl

theorem assemble_mems_size : (assemble d moduleName b).mems.size = S.arrs.length := by
  simp [assemble, indices_length]

theorem assemble_vars_init (x : VarDecl) (hx : x ∈ (assemble d moduleName b).vars) : x.init = none := by
  rw [← Array.mem_toList_iff, assemble_vars_toList] at hx
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with ((((hx | ⟨e, _, rfl⟩) | ⟨e, _, rfl⟩) | ⟨e, _, rfl⟩) | ⟨e, _, rfl⟩) | ⟨e, _, rfl⟩ <;> first | rfl | (rcases hx with rfl | rfl <;> rfl)

theorem assemble_comb : (assemble d moduleName b).comb.toList = defaultItems d ++ b.binds ++ b.outs := by
  simp [assemble]

theorem assemble_seq : (assemble d moduleName b).seq =
    #[{ clock := "clk", body := seqAll b.seq }] := by
  simp [assemble]

end assembled3

end Lower
end XBlue
