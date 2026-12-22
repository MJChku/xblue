-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import Mathlib.Logic.Function.Basic

/-!
# Packed memories

A rule design's synchronous array is one bit vector holding `depth` words of
`dw` bits, word `i` in bits `[i * dw, (i + 1) * dw)`. This file gives its
reads, its (lane-masked) writes, and the word-addressed view
`WordMemory.ofPacked` in which a full-word write is a function update.

Out-of-range words read as 0 and out-of-range writes are dropped (bits past
the vector are 0 for `extractLsb'` and are cut off by `setSlice`), which is
also how the lowering's SystemVerilog memories (`VB.Expr.mem`, `VB.LVal.mem`)
behave.
-/

namespace XBlue

/-- `x` with bits `[lo, lo + v)` replaced by `y`; bits past `x` are dropped. -/
def setSlice {w v : Nat} (x : BitVec w) (lo : Nat) (y : BitVec v) : BitVec w :=
  (x &&& ~~~((BitVec.allOnes v).setWidth w <<< lo)) ||| (y.setWidth w <<< lo)

theorem getLsbD_setSlice {w v : Nat} (x : BitVec w) (lo : Nat) (y : BitVec v) (i : Nat) :
    (setSlice x lo y).getLsbD i =
      if lo ≤ i ∧ i < lo + v then (decide (i < w) && y.getLsbD (i - lo)) else x.getLsbD i := by
  unfold setSlice
  by_cases hw : i < w
  · simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hw, decide_true, Bool.true_and]
    by_cases hlo : i < lo
    · have : ¬ (lo ≤ i ∧ i < lo + v) := by omega
      simp [hlo, this]
    · by_cases hv : i - lo < v
      · have : lo ≤ i ∧ i < lo + v := by omega
        have hw' : i - lo < w := by omega
        simp [hlo, hv, this, hw']
      · have : ¬ (lo ≤ i ∧ i < lo + v) := by omega
        have hy : y.getLsbD (i - lo) = false := BitVec.getLsbD_of_ge y _ (by omega)
        simp [hlo, hv, this, hy]
  · simp only [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt hw)]
    split <;> simp [hw]

namespace Memory

/-- Width of a packed memory of `depth` words of `dw` bits. -/
abbrev packedWidth (aw dw : Nat) (depth : Nat := 2^aw) : Nat := depth * dw

/-- Number of write-mask lanes of a `dw`-bit word with `granule`-bit lanes
    (the last lane may be partial). -/
abbrev maskWidth (dw : Nat) (granule : Nat := 8) : Nat := (dw + granule - 1) / granule

/-- Width of a bit offset into a packed memory: wide enough for
    `index * dw` (`index < 2^aw`, `dw < 2^(dw+1)`). -/
def offsetWidth (aw dw : Nat) : Nat := aw + dw + 1

/-- The bit offset of word `index`, as a bit vector (so that `bv_decide`
    reads offsets as bit-vector arithmetic). -/
def offsetVal {aw : Nat} (index : BitVec aw) (dw : Nat) : BitVec (offsetWidth aw dw) :=
  index.setWidth (offsetWidth aw dw) * BitVec.ofNat (offsetWidth aw dw) dw

@[simp] theorem offsetVal_toNat {aw : Nat} (index : BitVec aw) (dw : Nat) :
    (offsetVal index dw).toNat = index.toNat * dw := by
  have hi := index.isLt
  have hd : dw < 2 ^ (dw + 1) := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ dw))
  have hpow : 2 ^ offsetWidth aw dw = 2 ^ aw * 2 ^ (dw + 1) := by
    simp [offsetWidth, Nat.pow_add, Nat.pow_succ, Nat.mul_assoc]
  have hdw : dw < 2 ^ offsetWidth aw dw := by
    rw [hpow]; exact Nat.lt_of_lt_of_le hd (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  have hiw : index.toNat < 2 ^ offsetWidth aw dw := by
    rw [hpow]; exact Nat.lt_of_lt_of_le hi (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have hprod : index.toNat * dw < 2 ^ offsetWidth aw dw := by
    rw [hpow]; exact Nat.mul_lt_mul'' hi hd
  simp only [offsetVal, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hdw, Nat.mod_eq_of_lt hiw, Nat.mod_eq_of_lt hprod]

/-- Word `index` of a packed memory (0 when out of range). -/
def readVal {aw dw : Nat} {mw : Nat} (memory : BitVec mw) (index : BitVec aw) : BitVec dw :=
  memory.extractLsb' (offsetVal index dw).toNat dw

/-- Width of lane `lane` of a `dw`-bit word. -/
abbrev laneWidth (dw granule lane : Nat) : Nat := min granule (dw - granule * lane)

/-- Lane `lane` of a write port: when `en` and mask bit `lane` are set, the
    lane's bits of `data` replace those of word `index`. -/
def laneWriteVal {aw dw : Nat} {mw : Nat} (granule : Nat) (en : BitVec 1) (index : BitVec aw)
    (data : BitVec dw) (mask : BitVec (maskWidth dw granule)) (memory : BitVec mw) (lane : Nat) :
    BitVec mw :=
  if en &&& mask.extractLsb' lane 1 = 1#1 then
    setSlice memory (offsetVal index dw + BitVec.ofNat _ (granule * lane)).toNat
      (data.extractLsb' (granule * lane) (min granule (dw - granule * lane)))
  else memory

/-- One write port: without a mask the whole word is written when `en` is
    set; with a mask, lane by lane, lowest lane first. -/
def maskedLaneWriteVal {aw dw : Nat} {mw : Nat} (granule : Nat) (memory : BitVec mw)
    (en : BitVec 1) (index : BitVec aw) (data : BitVec dw) :
    Option (BitVec (maskWidth dw granule)) → BitVec mw
  | none => if en = 1#1 then setSlice memory (offsetVal index dw).toNat data else memory
  | some mask => (List.range (maskWidth dw granule)).foldl
      (laneWriteVal granule en index data mask) memory

/-- Byte lanes. -/
abbrev maskedWriteVal {aw dw mw : Nat} := @maskedLaneWriteVal aw dw mw 8

@[simp] theorem maskedLaneWriteVal_zero {aw dw : Nat} {mw : Nat} (granule : Nat)
    (memory : BitVec mw) (index : BitVec aw) (data : BitVec dw)
    (mask : Option (BitVec (maskWidth dw granule))) :
    maskedLaneWriteVal granule memory 0 index data mask = memory := by
  cases mask with
  | none => simp [maskedLaneWriteVal]
  | some mask =>
    simp only [maskedLaneWriteVal]
    generalize List.range (maskWidth dw granule) = lanes
    induction lanes generalizing memory with
    | nil => rfl
    | cons l ls ih =>
      have h0 : ∀ x : BitVec 1, ¬ ((0 : BitVec 1) &&& x = 1#1) := by decide
      simp only [List.foldl_cons, laneWriteVal, h0, if_false]
      exact ih memory

abbrev maskedWriteVal_zero {aw dw mw : Nat} := @maskedLaneWriteVal_zero aw dw mw 8

/-! ## Word-addressed view -/

/-- A memory as a function from addresses to words. -/
abbrev WordMemory (depth dw : Nat) := Fin depth → BitVec dw

namespace WordMemory

variable {depth dw : Nat}

def read (memory : WordMemory depth dw) (address : Fin depth) : BitVec dw := memory address

def write (memory : WordMemory depth dw) (address : Fin depth) (value : BitVec dw) :
    WordMemory depth dw :=
  Function.update memory address value

/-- Word `i` of a packed memory. -/
def ofPacked (packed : BitVec (depth * dw)) : WordMemory depth dw :=
  fun address => packed.extractLsb' (address.val * dw) dw

theorem ofPacked_setSlice (packed : BitVec (depth * dw)) (address : Fin depth)
    (value : BitVec dw) :
    ofPacked (setSlice packed (address.val * dw) value) = write (ofPacked packed) address value := by
  funext j
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ofPacked, write, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    getLsbD_setSlice]
  have hj := j.isLt
  have ha := address.isLt
  by_cases h : j = address
  · subst h
    simp only [Function.update_self]
    have hlt : j.val * dw + i < depth * dw := by
      have : (j.val + 1) * dw ≤ depth * dw := Nat.mul_le_mul_right _ hj
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    simp [hlt, hi]
  · rw [Function.update_of_ne h]
    have hne : j.val ≠ address.val := fun e => h (Fin.ext e)
    have : ¬ (address.val * dw ≤ j.val * dw + i ∧ j.val * dw + i < address.val * dw + dw) := by
      rintro ⟨h1, h2⟩
      rcases Nat.lt_or_gt_of_ne hne with hl | hl
      · have : (j.val + 1) * dw ≤ address.val * dw := Nat.mul_le_mul_right _ hl
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      · have : (address.val + 1) * dw ≤ j.val * dw := Nat.mul_le_mul_right _ hl
        rw [Nat.add_mul, Nat.one_mul] at this; omega
    simp [this, ofPacked, hi]

end WordMemory

/-- A rules read is a word-memory lookup. -/
theorem readVal_eq_word {aw dw : Nat} (memory : BitVec (packedWidth aw dw)) (index : BitVec aw) :
    readVal memory index = WordMemory.ofPacked memory index.toFin := by
  simp only [readVal, offsetVal_toNat, WordMemory.ofPacked]; rfl

/-- A full-word write port is a word-memory write. -/
theorem writeVal_eq_word {aw dw : Nat} (memory : BitVec (packedWidth aw dw))
    (index : BitVec aw) (data : BitVec dw) :
    WordMemory.ofPacked (maskedWriteVal memory 1 index data none) =
      WordMemory.write (WordMemory.ofPacked memory) index.toFin data := by
  simp only [maskedWriteVal, maskedLaneWriteVal, offsetVal_toNat]
  exact WordMemory.ofPacked_setSlice memory index.toFin data

end Memory

end XBlue
