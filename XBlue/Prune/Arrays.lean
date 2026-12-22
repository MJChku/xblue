import XBlue.Prune.Expr
namespace XBlue.Prune

/-- Packed arrays agree on the same selected data fields in every word. -/
def FieldAgree {mw : Nat} (fields : Bits) (dw : Nat) (x y : BitVec mw) : Prop :=
  ∀ bit, bit < mw → bit % dw ∈ fields → x.getLsbD bit = y.getLsbD bit

theorem FieldAgree.refl {mw : Nat} (fields : Bits) (dw : Nat) (x : BitVec mw) :
    FieldAgree fields dw x x := fun _ _ _ => rfl

theorem setSlice_bit {mw lw : Nat} (base : BitVec mw) (offset : Nat) (data : BitVec lw)
    (bit : Nat) (valid : bit < mw) :
    (XBlue.setSlice base offset data).getLsbD bit =
      if offset ≤ bit ∧ bit-offset < lw then data.getLsbD (bit-offset) else base.getLsbD bit := by
  simp only [XBlue.setSlice,BitVec.getLsbD_or,BitVec.getLsbD_and,
    BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_setWidth,BitVec.getLsbD_allOnes]
  by_cases low : bit < offset
  · simp [low,valid,show ¬offset ≤ bit by omega]
  · by_cases inside : bit-offset < lw
    · simp [low,inside,valid,show offset ≤ bit by omega,show bit-offset < mw by omega]
    · simp [low,inside,valid,show offset ≤ bit by omega,
        BitVec.getLsbD_of_ge,Nat.le_of_not_gt inside]

theorem fieldWrite {aw dw mw : Nat} (fields : Bits) (index : BitVec aw)
    (data data' : BitVec dw) (base base' : BitVec mw)
    (hdata : Agree fields data data') (hbase : FieldAgree fields dw base base') :
    FieldAgree fields dw
      (XBlue.setSlice base (XBlue.Memory.offsetVal index dw).toNat data)
      (XBlue.setSlice base' (XBlue.Memory.offsetVal index dw).toNat data') := by
  intro bit valid live
  rw [setSlice_bit _ _ _ _ valid,setSlice_bit _ _ _ _ valid,XBlue.Memory.offsetVal_toNat]
  split
  · rename_i inside
    have repr : bit = index.toNat*dw+(bit-index.toNat*dw) := by omega
    have field : bit % dw = bit-index.toNat*dw := by
      conv_lhs => rw [repr]
      simp only [Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,Nat.mod_eq_of_lt inside.2,Nat.mod_mod]
    exact hdata _ (field ▸ live)
  · exact hbase bit valid live

private theorem laneOffset {aw dw : Nat} (index : BitVec aw) (lane : Nat) (valid : lane < dw) :
    (XBlue.Memory.offsetVal index dw + BitVec.ofNat _ lane).toNat = index.toNat*dw+lane := by
  have hd : dw < 2^(dw+1) := lt_trans (Nat.lt_succ_self dw) Nat.lt_two_pow_self
  have hi := index.isLt
  have pow : 2^(XBlue.Memory.offsetWidth aw dw) = 2^aw * 2^(dw+1) := by
    simp [XBlue.Memory.offsetWidth,Nat.pow_add,Nat.mul_assoc]
  have bound : index.toNat*dw+lane < 2^(XBlue.Memory.offsetWidth aw dw) := by
    rw [pow]
    have : 0 < 2^aw := by positivity
    nlinarith
  have laneBound : lane < 2^(XBlue.Memory.offsetWidth aw dw) := by omega
  simp only [BitVec.toNat_add,XBlue.Memory.offsetVal_toNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt laneBound,Nat.mod_eq_of_lt bound]

theorem fieldLaneWrite {aw dw mw : Nat} (fields : Bits) (granule byte : Nat)
    (index : BitVec aw) (en : BitVec 1) (mask : BitVec (XBlue.Memory.maskWidth dw granule))
    (data data' : BitVec dw) (base base' : BitVec mw)
    (hdata : Agree fields data data') (hbase : FieldAgree fields dw base base') :
    FieldAgree fields dw
      (XBlue.Memory.laneWriteVal granule en index data mask base byte)
      (XBlue.Memory.laneWriteVal granule en index data' mask base' byte) := by
  unfold XBlue.Memory.laneWriteVal
  split
  · intro bit valid live
    rw [setSlice_bit _ _ _ _ valid,setSlice_bit _ _ _ _ valid]
    split
    · rename_i inside
      have laneValid : granule*byte < dw := by
        have := inside.2
        have := Nat.min_le_right granule (dw-granule*byte)
        omega
      rw [laneOffset index _ laneValid] at inside ⊢
      have small : granule*byte+(bit-(index.toNat*dw+granule*byte)) < dw := by
        have := Nat.min_le_right granule (dw-granule*byte)
        omega
      have repr : bit = index.toNat*dw+(granule*byte+(bit-(index.toNat*dw+granule*byte))) := by omega
      have field : bit % dw = granule*byte+(bit-(index.toNat*dw+granule*byte)) := by
        conv_lhs => rw [repr]
        simp only [Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,Nat.mod_eq_of_lt small,Nat.mod_mod]
      simp only [BitVec.getLsbD_extractLsb']
      rw [hdata _ (field ▸ live)]
    · exact hbase bit valid live
  · exact hbase

theorem fieldMaskedWrite {aw dw mw : Nat} (fields : Bits) (granule : Nat)
    (index : BitVec aw) (en : BitVec 1) (mask : Option (BitVec (XBlue.Memory.maskWidth dw granule)))
    (data data' : BitVec dw) (base base' : BitVec mw)
    (hdata : Agree fields data data') (hbase : FieldAgree fields dw base base') :
    FieldAgree fields dw
      (XBlue.Memory.maskedLaneWriteVal granule base en index data mask)
      (XBlue.Memory.maskedLaneWriteVal granule base' en index data' mask) := by
  cases mask with
  | none =>
    simp only [XBlue.Memory.maskedLaneWriteVal]
    split
    · exact fieldWrite fields index data data' base base' hdata hbase
    · exact hbase
  | some mask =>
    simp only [XBlue.Memory.maskedLaneWriteVal]
    generalize List.range (XBlue.Memory.maskWidth dw granule) = bytes
    induction bytes generalizing base base' with
    | nil => exact hbase
    | cons byte bytes ih =>
      exact ih _ _ (fieldLaneWrite fields granule byte index en mask data data' base base' hdata hbase)

end XBlue.Prune
