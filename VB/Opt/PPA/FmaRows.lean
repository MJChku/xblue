-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import VB.Opt.PPA.SignedProduct
import Init.Data.Nat.Bitwise.Lemmas

namespace VB.FmaRows

def sum3 {w} (x y z : Expr w) := Expr.bin .xor (.bin .xor x y) z

def carry3 {w} (x y z : Expr w) : Expr w :=
  .shift .shl (.bin .or (.bin .or (.bin .and x y) (.bin .and x z)) (.bin .and y z)) (.const 1#1)

private def majority (x y z : Nat) := (x &&& y) ||| (x &&& z) ||| (y &&& z)

private theorem three_bits (x y z : Nat) :
    (x ^^^ y ^^^ z) % 2 + 2 * (majority x y z % 2) = x%2 + y%2 + z%2 := by
  change (x ^^^ y ^^^ z) % 2^1 + 2 * (majority x y z % 2^1) = x%2^1+y%2^1+z%2^1
  simp only [majority, Nat.xor_mod_two_pow, Nat.or_mod_two_pow, Nat.and_mod_two_pow]
  simp only [Nat.pow_one]
  have bits (n : Nat) : n%2 = 0 ∨ n%2 = 1 := by omega
  rcases bits x with hx | hx <;> rcases bits y with hy | hy <;> rcases bits z with hz | hz <;>
    rw [hx,hy,hz] <;> decide

private theorem three_nat (n x y z : Nat) (hx : x < 2^n) (hy : y < 2^n) (hz : z < 2^n) :
    (x ^^^ y ^^^ z) + 2 * majority x y z = x+y+z := by
  induction n generalizing x y z with
  | zero => simp only [Nat.pow_zero] at hx hy hz
            have : x = 0 := by omega
            have : y = 0 := by omega
            have : z = 0 := by omega
            subst_vars; decide
  | succ n ih =>
    simp only [Nat.pow_succ] at hx hy hz
    have h := ih (x/2) (y/2) (z/2) (by omega) (by omega) (by omega)
    have hs : (x ^^^ y ^^^ z) / 2 = x/2 ^^^ y/2 ^^^ z/2 := by
      change (x ^^^ y ^^^ z) >>> 1 = _
      rw [Nat.shiftRight_xor_distrib, Nat.shiftRight_xor_distrib]
      simp only [Nat.shiftRight_eq_div_pow, Nat.pow_one]
    have hc : majority x y z / 2 = majority (x/2) (y/2) (z/2) := by
      change majority x y z >>> 1 = _
      simp only [majority, Nat.shiftRight_or_distrib, Nat.shiftRight_and_distrib]
      simp only [Nat.shiftRight_eq_div_pow, Nat.pow_one]
    have hb := three_bits x y z
    omega

private theorem compressor {w} (x y z : Expr w) (ρ : Env) (μ : Mems) :
    (sum3 x y z).eval ρ μ + (carry3 x y z).eval ρ μ = x.eval ρ μ + y.eval ρ μ + z.eval ρ μ := by
  apply BitVec.eq_of_toNat_eq
  simp only [sum3, carry3, Expr.eval, BinOp.eval, ShOp.eval, BitVec.toNat_add,
    BitVec.toNat_shiftLeft, BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_xor,
    Nat.shiftLeft_eq, Nat.add_mod_mod, Nat.mod_add_mod]
  have h := three_nat w _ _ _ (x.eval ρ μ).isLt (y.eval ρ μ).isLt (z.eval ρ μ).isLt
  simpa only [majority, Nat.mul_comm 2, BitVec.toNat_ofNat] using congrArg (· % 2^w) h

private theorem widen {n w} (x : BitVec n) : x.setWidth w = BitVec.ofNat w x.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

theorem product_full {n m p} (h : n + m ≤ p) (a : BitVec n) (b : BitVec m) :
    (a.setWidth p * b.setWidth p).toNat = a.toNat * b.toNat := by
  have hab : a.toNat * b.toNat < 2^(n+m) := by
    rw [Nat.pow_add]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt a.isLt))
      (Nat.mul_lt_mul_of_pos_left b.isLt (Nat.two_pow_pos _))
  simp only [BitVec.toNat_mul, BitVec.toNat_setWidth_of_le (show n ≤ p by omega),
    BitVec.toNat_setWidth_of_le (show m ≤ p by omega)]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hab (Nat.pow_le_pow_right (by decide) h))

def row {n k} (w : Nat) (a : Expr n) (digit : Expr k) (offset : Nat) : Expr w :=
  .bin .mul (.bin .mul (.zext w a) (.zext w digit)) (.const (BitVec.ofNat w (2^offset)))

theorem eval_row {n k} (w : Nat) (a : Expr n) (d : Expr k) (offset : Nat) (ρ : Env) (μ : Mems) :
    (row w a d offset).eval ρ μ = BitVec.ofNat w ((a.eval ρ μ).toNat * (d.eval ρ μ).toNat * 2^offset) := by
  simp only [row, Expr.eval, BinOp.eval, widen, ← BitVec.ofNat_mul]

/-- Three multiplier strips and two carry-save reductions, including the aligned addend. -/
def product {n m w} (a : Expr n) (b : Expr m) (c : Expr w) : Expr w :=
  let k := (m+2)/3
  let lo := row w a (.extract 0 k b) 0
  let mid := row w a (.extract k k b) k
  let hi := row w a (.shift .lshr b (.const (BitVec.ofNatLT (w := k+k) (k+k) Nat.lt_two_pow_self))) (k+k)
  let s := sum3 c lo mid
  let t := carry3 c lo mid
  .bin .add (sum3 s t hi) (carry3 s t hi)

private theorem decompose (x k : Nat) :
    x % 2^k + (x / 2^k % 2^k) * 2^k + (x / 2^(k+k)) * 2^(k+k) = x := by
  let q := 2^k
  have h0 := Nat.mod_add_div x q
  have h1 := Nat.mod_add_div (x/q) q
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
  change x % q + (x/q % q)*q + (x/q/q)*(q*q) = x
  calc
    _ = x % q + q * (x/q % q + q*(x/q/q)) := by
      rw [Nat.mul_add, ← Nat.add_assoc]
      ac_rfl
    _ = x := by rw [h1, h0]

theorem eval_product {n m w}
    (a : Expr n) (b : Expr m) (c : Expr w) (ρ : Env) (μ : Mems) :
    (product a b c).eval ρ μ = c.eval ρ μ + BitVec.ofNat w ((a.eval ρ μ).toNat * (b.eval ρ μ).toNat) := by
  unfold product
  simp only [Expr.eval, BinOp.eval, compressor, eval_row, ShOp.eval,
    BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNatLT, Nat.pow_zero, Nat.div_one, Nat.mul_one]
  rw [BitVec.add_assoc, BitVec.add_assoc]
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
  congr 2
  let x := (b.eval ρ μ).toNat
  let k := (m+2)/3
  let y := (a.eval ρ μ).toNat
  change y*(x % 2^k) + (y*(x/2^k % 2^k)*2^k + y*(x/2^(k+k))*2^(k+k)) = y*x
  rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_add, ← Nat.mul_add, ← Nat.add_assoc, decompose]

def mkAdd {w} (fold : Expr w → Expr w) (a c : Expr w) : Expr w :=
  match a with
  | .zext (w := p) _ (.bin .mul (.zext (w := n) _ x) (.zext (w := m) _ y)) =>
    if (w == 49 || w == 107) && n + m ≤ p && n ≥ 16 && m ≥ 16 then product x y c
    else fold (.bin .add a c)
  | _ => fold (.bin .add a c)

theorem eval_mkAdd {w} (fold : Expr w → Expr w) (a c : Expr w) (ρ : Env) (μ : Mems)
    (hf : ∀ e, (fold e).eval ρ μ = e.eval ρ μ) :
    (mkAdd fold a c).eval ρ μ = (Expr.bin .add a c).eval ρ μ := by
  unfold mkAdd
  split
  · split
    · rename_i h
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      rw [eval_product]
      simp only [Expr.eval, BinOp.eval, widen (n := _) (w := w), product_full h.1.1.2]
      rw [BitVec.add_comm]
    · apply hf
  · apply hf

def mkBin {w} (fold : Expr w → Expr w) (op : BinOp) (a b : Expr w) : Expr w :=
  match op with
  | .add => mkAdd fold a b
  | op => SignedProduct.mkBin fold op a b

theorem eval_mkBin {w} (fold : Expr w → Expr w) (op : BinOp) (a b : Expr w)
    (ρ : Env) (μ : Mems) (hf : ∀ e, (fold e).eval ρ μ = e.eval ρ μ) :
    (mkBin fold op a b).eval ρ μ = (Expr.bin op a b).eval ρ μ := by
  unfold mkBin
  split
  · apply eval_mkAdd _ _ _ _ _ hf
  · apply SignedProduct.eval_mkBin _ _ _ _ _ _ hf

end VB.FmaRows
