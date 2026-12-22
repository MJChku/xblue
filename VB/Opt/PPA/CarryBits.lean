-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Init.Data.BitVec.Bitblast
import Init.Data.Nat.Mod

namespace PPA.CarryBits

/-- One group of sum bits. The lower bits produce its carry independently. -/
def block {w} (a b : BitVec w) (lo n : Nat) : BitVec w :=
  let carry := ((~~~(b.extractLsb' 0 lo)).ult (a.extractLsb' 0 lo))
  let part := a.extractLsb' lo n + b.extractLsb' lo n + (BitVec.ofBool carry).setWidth n
  part.setWidth w <<< lo

def groups {w} (a b : BitVec w) (step : Nat) : Nat → BitVec w
  | 0 => 0
  | g + 1 => groups a b step g ||| block a b (g*step) (min step (w - g*step))

private theorem window (x w lo n : Nat) (h : lo+n ≤ w) :
    x % 2^w / 2^lo % 2^n = x / 2^lo % 2^n := by
  have hp : 2^w = 2^lo * 2^(w-lo) := by rw [← Nat.pow_add]; congr 1; omega
  rw [hp, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega))]

private theorem digit {w} (a b : BitVec w) (lo n : Nat) (h : lo+n ≤ w) :
    a.extractLsb' lo n + b.extractLsb' lo n +
      (BitVec.ofBool ((~~~(b.extractLsb' 0 lo)).ult (a.extractLsb' 0 lo))).setWidth n =
      (a+b).extractLsb' lo n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_setWidth, BitVec.ult, BitVec.toNat_not, Nat.pow_zero, Nat.div_one]
  rw [window _ _ _ _ h, Nat.add_div (Nat.two_pow_pos lo)]
  have ha := Nat.mod_lt a.toNat (Nat.two_pow_pos lo)
  have hb := Nat.mod_lt b.toNat (Nat.two_pow_pos lo)
  by_cases hc : 2^lo ≤ a.toNat % 2^lo + b.toNat % 2^lo
  · have hc' : 2^lo-1-b.toNat%2^lo < a.toNat%2^lo := by omega
    simp [hc, hc', Nat.add_mod_mod, Nat.mod_add_mod]
  · have hc' : ¬2^lo-1-b.toNat%2^lo < a.toNat%2^lo := by omega
    simp [hc, hc', Nat.add_mod_mod, Nat.mod_add_mod]

private theorem groups_bit {w} (a b : BitVec w) (step g i : Nat) (hi : i < w) :
    (groups a b step g).getLsbD i = (decide (i < g*step) && (a+b).getLsbD i) := by
  induction g with
  | zero => simp [groups]
  | succ g ih =>
    simp only [groups, BitVec.getLsbD_or, ih, block, BitVec.getLsbD_shiftLeft, hi,
      decide_true, Bool.true_and, Nat.succ_mul]
    by_cases below : i < g*step
    · have hlt : i < g*step+step := by omega
      simp [below, hlt]
    · have hw : g*step + min step (w-g*step) ≤ w := by omega
      rw [digit _ _ _ _ hw, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
      have he : g*step+(i-g*step) = i := by omega
      have hd : i-g*step < w := by omega
      have hiff : i-g*step < min step (w-g*step) ↔ i < g*step+step := by omega
      simp [below, hd, hiff, he]

theorem full {w} (a b : BitVec w) (step g : Nat) (h : w ≤ g*step) : groups a b step g = a+b := by
  ext i hi
  change (groups a b step g).getLsbD i = (a+b).getLsbD i
  rw [groups_bit _ _ _ _ _ hi]
  simp [Nat.lt_of_lt_of_le hi h]

end PPA.CarryBits
