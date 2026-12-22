-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import XBlue.Lower
import VB.Proof.WellShaped
import VB.Proof.EvalReads

/-!
# L3: write ports are memory writes

`portStmt`, executed as a nonblocking statement, updates the words of the
`VB` memory exactly as `Memory.maskedLaneWriteVal` updates the packed
array (`portStmt_exec`).
-/

namespace XBlue
namespace Lower

open VB (VarId MemId Stmt LVal Val)

/-- `VB`'s bit insertion is `setSlice`. -/
theorem insertBits_eq_setSlice {W v : Nat} (old : BitVec W) (lo : Nat) (x : BitVec v) :
    VB.insertBits old lo x = setSlice old lo x := rfl

theorem Val.insert_get {v : Nat} (old : Val) (lo : Nat) (x : BitVec v) :
    (old.insert lo x).get old.w = setSlice old.bv lo x := by
  unfold VB.Val.insert
  split
  · rename_i h
    obtain ⟨h1, h2⟩ := h
    simp only [VB.Val.get, dite_true]
    subst h1
    obtain ⟨w, bv⟩ := old
    simp only at h2
    subst h2
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_setSlice]
    simp [hi]
  · simp [VB.Val.get, insertBits_eq_setSlice]

theorem Val.insert_w' {v : Nat} (old : Val) (lo : Nat) (x : BitVec v) :
    (old.insert lo x).w = old.w := by
  unfold VB.Val.insert; split <;> rfl

/-- The word array `W` holds the packed memory `p` (`depth` words of `dw` bits;
    every address, out-of-range words read 0 on both sides). -/
structure Packed (W : Array Val) (depth dw : Nat) (p : BitVec (depth * dw)) : Prop where
  size : W.size = depth
  width : ∀ v ∈ W, v.w = dw
  word : ∀ i, (W.getD i (Val.zero dw)).get dw = p.extractLsb' (i * dw) dw

/-- Bits of word `i` after writing bits `[lo, lo + v)` of word `a`. -/
theorem getLsbD_setSlice_word {depth dw lo v : Nat} (p : BitVec (depth * dw)) (a : Nat)
    (y : BitVec v) (hlv : lo + v ≤ dw) (i j : Nat) (hj : j < dw) :
    (setSlice p (a * dw + lo) y).getLsbD (i * dw + j) =
      if i = a ∧ lo ≤ j ∧ j < lo + v then
        (decide (i * dw + j < depth * dw) && y.getLsbD (j - lo))
      else p.getLsbD (i * dw + j) := by
  rw [getLsbD_setSlice]
  have e1 : (a * dw + lo ≤ i * dw + j ∧ i * dw + j < a * dw + lo + v) ↔
      (i = a ∧ lo ≤ j ∧ j < lo + v) := by
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_trichotomy i a with h | h | h
      · have : (i + 1) * dw ≤ a * dw := Nat.mul_le_mul_right _ h
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      · subst h; omega
      · have : (a + 1) * dw ≤ i * dw := Nat.mul_le_mul_right _ h
        rw [Nat.add_mul, Nat.one_mul] at this; omega
    · rintro ⟨rfl, h1, h2⟩; omega
  by_cases hc : i = a ∧ lo ≤ j ∧ j < lo + v
  · rw [if_pos (e1.2 hc), if_pos hc]
    obtain ⟨rfl, h1, h2⟩ := hc
    congr 2
    omega
  · rw [if_neg (fun h => hc (e1.1 h)), if_neg hc]

/-- Writing bits `[lo, lo + v)` of word `a` keeps the packed correspondence. -/
theorem Packed.modify {W : Array Val} {depth dw : Nat} {p : BitVec (depth * dw)}
    (h : Packed W depth dw p) (a lo : Nat) {v : Nat} (y : BitVec v) (hlv : lo + v ≤ dw) :
    Packed (W.modify a (·.insert lo y)) depth dw (setSlice p (a * dw + lo) y) := by
  refine ⟨by simpa using h.size, ?_, ?_⟩
  · exact VB.Array.all_w_modify W dw a _ (fun x => Val.insert_w' _ _ _) h.width
  · intro i
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_extractLsb']
    simp only [hj, decide_true, Bool.true_and]
    rw [getLsbD_setSlice_word p a y hlv i j hj]
    have hold : ∀ i, (W.getD i (Val.zero dw)).get dw = p.extractLsb' (i * dw) dw := h.word
    have hbit : ∀ i, ((W.getD i (Val.zero dw)).get dw).getLsbD j = p.getLsbD (i * dw + j) := by
      intro i
      rw [hold i, BitVec.getLsbD_extractLsb']
      simp [hj]
    by_cases ha : a < W.size
    · rw [VB.Array.getD_modify' _ _ _ _ _ ha]
      by_cases hai : a = i
      · subst hai
        rw [if_pos rfl]
        have hmem : W.getD a (Val.zero dw) ∈ W := by
          rw [VB.Array.getD_of_lt' _ _ _ ha]; exact Array.getElem_mem _
        have hw := h.width _ hmem
        have hb := hbit a
        generalize W.getD a (Val.zero dw) = old at hw hb ⊢
        obtain ⟨w0, bv⟩ := old
        simp only at hw
        subst hw
        have e := Val.insert_get ⟨w0, bv⟩ lo y
        simp only at e
        rw [e, getLsbD_setSlice]
        have hlt : a * w0 + j < depth * w0 := by
          have : (a + 1) * w0 ≤ depth * w0 := Nat.mul_le_mul_right _ (by have := h.size; omega)
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        by_cases hc : lo ≤ j ∧ j < lo + v
        · rw [if_pos hc, if_pos ⟨rfl, hc⟩]
          simp [hj, hlt]
        · rw [if_neg hc, if_neg (fun h' => hc h'.2)]
          simpa [VB.Val.get] using hb
      · rw [if_neg hai, hbit i, if_neg (fun h' => hai h'.1.symm)]
    · rw [VB.Array.modify_of_ge _ _ _ ha, hbit i]
      by_cases hc : i = a ∧ lo ≤ j ∧ j < lo + v
      · rw [if_pos hc]
        obtain ⟨rfl, _⟩ := hc
        have : depth ≤ i := by have := h.size; omega
        have h2 : depth * dw ≤ i * dw := Nat.mul_le_mul_right _ this
        have h3 : ¬ i * dw + j < depth * dw := by omega
        simp only [h3, decide_false, Bool.false_and]
        exact BitVec.getLsbD_of_ge _ _ (by omega)
      · rw [if_neg hc]

/-! ## Memory writes -/

/-- Memory `k` of `pend` holds the packed array `arr`. -/
structure Shaped (shape : ArrayShape) (k : MemId) (pend : VB.Env × VB.Mems)
    (arr : BitVec (arrayWidth shape)) : Prop where
  packed : Packed (pend.2.getD k #[]) shape.depth shape.2 arr
  lt : k < pend.2.size

/-- `pend'` differs from `pend` only in the words of memory `k`. -/
structure Frame (k : MemId) (pend pend' : VB.Env × VB.Mems) : Prop where
  env : pend'.1 = pend.1
  size : pend'.2.size = pend.2.size
  other : ∀ k', k' ≠ k → pend'.2.getD k' #[] = pend.2.getD k' #[]

theorem Frame.refl (k : MemId) (pend : VB.Env × VB.Mems) : Frame k pend pend :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

theorem Frame.trans {k : MemId} {a b c : VB.Env × VB.Mems} (h1 : Frame k a b) (h2 : Frame k b c) :
    Frame k a c :=
  ⟨h2.env.trans h1.env, h2.size.trans h1.size, fun k' hk => (h2.other k' hk).trans (h1.other k' hk)⟩

theorem write_step {shape : ArrayShape} {k : MemId} {pend : VB.Env × VB.Mems}
    {arr : BitVec (arrayWidth shape)} (h : Shaped shape k pend arr) (a lo : Nat) {v : Nat}
    (y : BitVec v) (hlv : lo + v ≤ shape.2) :
    Shaped shape k (pend.1, pend.2.modify k (·.modify a (·.insert lo y)))
      (setSlice arr (a * shape.2 + lo) y) ∧
    Frame k pend (pend.1, pend.2.modify k (·.modify a (·.insert lo y))) := by
  have hk := h.lt
  refine ⟨⟨?_, by simpa using hk⟩, ⟨rfl, by simp, ?_⟩⟩
  · rw [VB.Array.getD_modify' _ _ _ _ _ hk, if_pos rfl]
    exact h.packed.modify a lo y hlv
  · intro k' hk'
    rw [VB.Array.getD_modify' _ _ _ _ _ hk, if_neg (fun e => hk' e.symm)]

theorem laneOffset_toNat {aw dw : Nat} (index : BitVec aw) (n : Nat) (h : n < dw) :
    (Memory.offsetVal index dw + BitVec.ofNat (Memory.offsetWidth aw dw) n).toNat =
      index.toNat * dw + n := by
  have hi := index.isLt
  have hd : dw < 2 ^ (dw + 1) := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ dw))
  have hpow : 2 ^ Memory.offsetWidth aw dw = 2 ^ aw * 2 ^ (dw + 1) := by
    simp [Memory.offsetWidth, Nat.pow_add, Nat.pow_succ, Nat.mul_assoc]
  have hsum : index.toNat * dw + n < 2 ^ Memory.offsetWidth aw dw := by
    rw [hpow]
    have h1 : (index.toNat + 1) * dw ≤ 2 ^ aw * dw := Nat.mul_le_mul_right _ hi
    have h2 : 2 ^ aw * dw < 2 ^ aw * 2 ^ (dw + 1) := Nat.mul_lt_mul_of_pos_left hd (Nat.two_pow_pos _)
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hn : n < 2 ^ Memory.offsetWidth aw dw := by omega
  rw [BitVec.toNat_add, Memory.offsetVal_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt hsum]

theorem lane_lt {dw g l : Nat} (h : l < Memory.maskWidth dw g) : g * l < dw := by
  have hg : 0 < g := by
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp [Memory.maskWidth] at h
    · exact hg
  have h1 : l + 1 ≤ (dw + g - 1) / g := h
  rw [Nat.le_div_iff_mul_le hg] at h1
  have : g * l + g ≤ dw + g - 1 := by rw [Nat.mul_comm]; nlinarith
  omega

theorem lane_fit {dw g l : Nat} (h : l < Memory.maskWidth dw g) :
    g * l + Memory.laneWidth dw g l ≤ dw := by
  have := lane_lt h
  simp only [Memory.laneWidth]; omega

/-- A variable's value at width `w`. -/
abbrev evVar (ρ : VB.Env) (x : VarId) (w : Nat) : BitVec w := (ρ.getD x (Val.zero w)).get w

theorem exec_memAssign (μ : VB.Mems) (ρ : VB.Env) (pend : VB.Env × VB.Mems)
    (k idx aw lo v : Nat) (e : VB.Expr v) :
    (Stmt.assign true (LVal.mem k (VB.Expr.var idx aw) lo v) e).exec μ ρ pend =
      (ρ, (pend.1, pend.2.modify k
        (·.modify (evVar ρ idx aw).toNat (·.insert lo (e.eval ρ μ))))) := by
  simp [Stmt.exec, LVal.loc, VB.Loc.write, evVar, VB.Expr.eval]

theorem exec_ite (μ : VB.Mems) (c : VB.Expr 1) (t e : Stmt) (ρ : VB.Env) (pend : VB.Env × VB.Mems) :
    (Stmt.ite c t e).exec μ ρ pend =
      if (c.eval ρ μ).getLsbD 0 then t.exec μ ρ pend else e.exec μ ρ pend := by
  simp only [Stmt.exec]

theorem laneStmt_exec (shape : ArrayShape) (k : MemId) (en idx data mask : VarId) (l : Nat)
    (hl : l < Memory.maskWidth shape.2 shape.granule) (μ : VB.Mems) (ρ : VB.Env)
    (pend : VB.Env × VB.Mems) (arr : BitVec (arrayWidth shape)) (h : Shaped shape k pend arr) :
    let r := (laneStmt shape k en idx data mask l).exec μ ρ pend
    r.1 = ρ ∧
    Shaped shape k r.2 (Memory.laneWriteVal shape.granule (evVar ρ en 1) (evVar ρ idx shape.1)
      (evVar ρ data shape.2) (evVar ρ mask (Memory.maskWidth shape.2 shape.granule)) arr l) ∧
    Frame k pend r.2 := by
  intro r
  have hc : ((VB.Expr.bin VB.BinOp.and (VB.Expr.var en 1)
      (VB.Expr.extract l 1 (VB.Expr.var mask (Memory.maskWidth shape.2 shape.granule)))).eval ρ μ).getLsbD 0
        = true ↔ (evVar ρ en 1 &&& (evVar ρ mask (Memory.maskWidth shape.2 shape.granule)).extractLsb' l 1
          = 1#1) := by
    rw [← Expr.getLsbD_zero_iff]; rfl
  simp only [r]
  unfold laneStmt Memory.laneWriteVal
  by_cases hcond : evVar ρ en 1 &&& (evVar ρ mask (Memory.maskWidth shape.2 shape.granule)).extractLsb' l 1
      = 1#1
  · rw [exec_ite, if_pos (hc.2 hcond), exec_memAssign, if_pos hcond]
    refine ⟨rfl, ?_⟩
    have hfit := lane_fit hl
    have hoff := laneOffset_toNat (evVar ρ idx shape.1) (shape.granule * l) (by have := lane_lt hl; exact this)
    have := write_step h (evVar ρ idx shape.1).toNat (shape.granule * l)
      ((evVar ρ data shape.2).extractLsb' (shape.granule * l)
        (Memory.laneWidth shape.2 shape.granule l)) hfit
    simp only [Memory.laneWidth] at this ⊢
    rw [hoff]
    simpa [VB.Expr.eval, evVar] using this
  · have hn : ¬ ((VB.Expr.bin VB.BinOp.and (VB.Expr.var en 1)
      (VB.Expr.extract l 1 (VB.Expr.var mask (Memory.maskWidth shape.2 shape.granule)))).eval ρ μ).getLsbD 0
        = true := fun h' => hcond (hc.1 h')
    rw [exec_ite, if_neg hn, if_neg hcond]
    exact ⟨rfl, h, Frame.refl _ _⟩

theorem exec_seq (μ : VB.Mems) (a b : Stmt) (ρ : VB.Env) (pend : VB.Env × VB.Mems) :
    (Stmt.seq a b).exec μ ρ pend =
      b.exec μ (a.exec μ ρ pend).1 (a.exec μ ρ pend).2 := by
  simp only [Stmt.exec]

theorem lanes_exec (shape : ArrayShape) (k : MemId) (en idx data mask : VarId) (μ : VB.Mems)
    (ρ : VB.Env) : ∀ (ls : List Nat), (∀ l ∈ ls, l < Memory.maskWidth shape.2 shape.granule) →
    ∀ (pend : VB.Env × VB.Mems) (arr : BitVec (arrayWidth shape)), Shaped shape k pend arr →
    let r := (ls.foldr (fun l acc => Stmt.seq (laneStmt shape k en idx data mask l) acc)
      Stmt.skip).exec μ ρ pend
    r.1 = ρ ∧ Shaped shape k r.2
      (ls.foldl (Memory.laneWriteVal shape.granule (evVar ρ en 1) (evVar ρ idx shape.1)
        (evVar ρ data shape.2) (evVar ρ mask (Memory.maskWidth shape.2 shape.granule))) arr) ∧
    Frame k pend r.2
  | [], _, pend, arr, h => ⟨rfl, h, Frame.refl _ _⟩
  | l :: ls, hls, pend, arr, h => by
    intro r
    obtain ⟨e1, h1, f1⟩ := laneStmt_exec shape k en idx data mask l (hls l (by simp)) μ ρ pend arr h
    obtain ⟨e2, h2, f2⟩ := lanes_exec shape k en idx data mask μ ρ ls
      (fun l' hl' => hls l' (by simp [hl'])) _ _ h1
    simp only [r, List.foldr_cons, List.foldl_cons]
    rw [exec_seq, e1]
    exact ⟨e2, h2, f1.trans f2⟩

/-- One port, executed as a nonblocking statement, is `AW.apply` on the packed
    array, word by word (stronger form, with the frame). -/
theorem portStmt_exec' (shape : ArrayShape) (k : MemId) (en idx data : VarId)
    (mask : Option VarId) (μ : VB.Mems) (ρ : VB.Env) (pend : VB.Env × VB.Mems)
    (arr : BitVec (arrayWidth shape)) (h : Shaped shape k pend arr) :
    let r := (portStmt shape k en idx data mask).exec μ ρ pend
    r.1 = ρ ∧ Shaped shape k r.2
      (Memory.maskedLaneWriteVal shape.granule arr (evVar ρ en 1) (evVar ρ idx shape.1)
        (evVar ρ data shape.2)
        (mask.map fun x => evVar ρ x (Memory.maskWidth shape.2 shape.granule))) ∧
    Frame k pend r.2 := by
  intro r
  cases mask with
  | some mk =>
    simp only [r, portStmt, Option.map_some, Memory.maskedLaneWriteVal]
    exact lanes_exec shape k en idx data mk μ ρ _ (fun l hl => List.mem_range.1 hl) pend arr h
  | none =>
    simp only [r, portStmt, Option.map_none, Memory.maskedLaneWriteVal]
    have hc : ((VB.Expr.var en 1).eval ρ μ).getLsbD 0 = true ↔ evVar ρ en 1 = 1#1 := by
      rw [← Expr.getLsbD_zero_iff]; rfl
    by_cases hen : evVar ρ en 1 = 1#1
    · rw [exec_ite, if_pos (hc.2 hen), exec_memAssign, if_pos hen]
      have := write_step h (evVar ρ idx shape.1).toNat 0 (evVar ρ data shape.2) (by omega)
      refine ⟨rfl, ?_⟩
      rw [Memory.offsetVal_toNat]
      simpa [VB.Expr.eval, evVar] using this
    · have hn : ¬ ((VB.Expr.var en 1).eval ρ μ).getLsbD 0 = true := fun h' => hen (hc.1 h')
      rw [exec_ite, if_neg hn, if_neg hen]
      exact ⟨rfl, h, Frame.refl _ _⟩

/-- **L3.** One port, executed as a nonblocking statement, is `AW.apply` on the
    packed array, word by word. -/
theorem portStmt_exec (shape : ArrayShape) (k : VB.MemId) (en idx data : VB.VarId)
    (mask : Option VB.VarId) (μ : VB.Mems) (ρ : VB.Env) (pend : VB.Env × VB.Mems)
    (arr : BitVec (arrayWidth shape))
    (hk : ∀ i, ((pend.2.getD k #[]).getD i (VB.Val.zero shape.2)).get shape.2 =
      arr.extractLsb' (i * shape.2) shape.2)
    (hsize : (pend.2.getD k #[]).size = shape.depth ∧ k < pend.2.size)
    (hw : ∀ v ∈ pend.2.getD k #[], v.w = shape.2) :
    let r := (portStmt shape k en idx data mask).exec μ ρ pend
    let ev (x : VB.VarId) (w : Nat) : BitVec w := (ρ.getD x (VB.Val.zero w)).get w
    ∀ i, ((r.2.2.getD k #[]).getD i (VB.Val.zero shape.2)).get shape.2 =
      (Memory.maskedLaneWriteVal shape.granule arr (ev en 1) (ev idx shape.1) (ev data shape.2)
        (mask.map fun x => ev x (Memory.maskWidth shape.2 shape.granule))).extractLsb'
          (i * shape.2) shape.2 := by
  intro r ev i
  have := (portStmt_exec' shape k en idx data mask μ ρ pend arr ⟨⟨hsize.1, hw, hk⟩, hsize.2⟩).2.1
  exact this.packed.word i

end Lower
end XBlue
