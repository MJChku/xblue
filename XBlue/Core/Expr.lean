-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

/-
  XBlue.Expr — combinational expressions with typed variables.

  `var` takes a typed index `V w`, which makes renaming (`map`) total and
  collision-free, as lowering a chain of rules needs. Besides the operators
  of SystemVerilog, an expression may read a word of a packed array
  (`aread`) and update a run-time slice of a vector (`dynUpdate`).

  The operators' meaning is SystemVerilog's, as fixed by `VB.Ops` (division
  and remainder by zero give 0). `toVB` translates an expression into a
  `VB.Expr` over numbered variables and memories, and `eval_toVB` says the
  translation means the same thing.
-/
import XBlue.Core.Basic
import XBlue.Core.Memory
import VB.Sem
import Mathlib.Tactic
import Std.Data.HashMap

namespace XBlue

/-- Width of the part-select `[hi:lo]`. -/
@[inline] def sliceWidth (hi lo : Nat) : Nat := hi + 1 - lo

/-- Same-width binary operators. `shl`/`shr` are logical shifts and `ashr`
    the arithmetic shift, by the unsigned value of the right operand. -/
inductive BinOp where
  | add | sub | mul | urem | srem
  | and | or | xor
  | shl | shr | ashr
  | udiv | sdiv
  deriving DecidableEq, Repr

/-- Comparisons; `u*` unsigned, `s*` two's complement. -/
inductive CmpOp where
  | eq | ne
  | ult | ule | ugt | uge
  | slt | sle | sgt | sge
  deriving DecidableEq, Repr

/-- The meaning of a binary operator. -/
def Expr.binVal {w : Nat} : BinOp → BitVec w → BitVec w → BitVec w
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .urem, x, y => VB.BinOp.eval .umod x y
  | .srem, x, y => VB.BinOp.eval .srem x y
  | .and, x, y => x &&& y
  | .or, x, y => x ||| y
  | .xor, x, y => x ^^^ y
  | .shl, x, y => x <<< y.toNat
  | .shr, x, y => x >>> y.toNat
  | .ashr, x, y => x.sshiftRight y.toNat
  | .udiv, x, y => VB.BinOp.eval .udiv x y
  | .sdiv, x, y => VB.BinOp.eval .sdiv x y

/-- The meaning of a comparison. -/
def Expr.cmpVal {w : Nat} : CmpOp → BitVec w → BitVec w → BitVec 1
  | .eq, x, y => if x = y then 1#1 else 0#1
  | .ne, x, y => if x = y then 0#1 else 1#1
  | .ult, x, y => if x.ult y then 1#1 else 0#1
  | .ule, x, y => if x.ule y then 1#1 else 0#1
  | .ugt, x, y => if y.ult x then 1#1 else 0#1
  | .uge, x, y => if y.ule x then 1#1 else 0#1
  | .slt, x, y => if x.slt y then 1#1 else 0#1
  | .sle, x, y => if x.sle y then 1#1 else 0#1
  | .sgt, x, y => if y.slt x then 1#1 else 0#1
  | .sge, x, y => if y.sle x then 1#1 else 0#1

/-- The meaning of a binary operator. -/
abbrev BinOp.eval {w : Nat} (op : BinOp) (x y : BitVec w) : BitVec w := Expr.binVal op x y

/-- The meaning of a comparison. -/
abbrev CmpOp.eval {w : Nat} (op : CmpOp) (x y : BitVec w) : BitVec 1 := Expr.cmpVal op x y

/-- The operator as a `VB` expression. -/
def BinOp.toVB {w : Nat} : BinOp → VB.Expr w → VB.Expr w → VB.Expr w
  | .add, x, y => .bin .add x y
  | .sub, x, y => .bin .sub x y
  | .mul, x, y => .bin .mul x y
  | .urem, x, y => .bin .umod x y
  | .srem, x, y => .bin .srem x y
  | .and, x, y => .bin .and x y
  | .or, x, y => .bin .or x y
  | .xor, x, y => .bin .xor x y
  | .shl, x, y => .shift .shl x y
  | .shr, x, y => .shift .lshr x y
  | .ashr, x, y => .shift .ashr x y
  | .udiv, x, y => .bin .udiv x y
  | .sdiv, x, y => .bin .sdiv x y

/-- The comparison as a `VB` expression (`>`/`≥` swap their operands). -/
def CmpOp.toVB {w : Nat} : CmpOp → VB.Expr w → VB.Expr w → VB.Expr 1
  | .eq, x, y => .cmp .eq x y
  | .ne, x, y => .cmp .ne x y
  | .ult, x, y => .cmp .ult x y
  | .ule, x, y => .cmp .ule x y
  | .ugt, x, y => .cmp .ult y x
  | .uge, x, y => .cmp .ule y x
  | .slt, x, y => .cmp .slt x y
  | .sle, x, y => .cmp .sle x y
  | .sgt, x, y => .cmp .slt y x
  | .sge, x, y => .cmp .sle y x

theorem ofBool_eq_ite (b : Bool) : BitVec.ofBool b = if b = true then 1#1 else 0#1 := by
  cases b <;> rfl

theorem BinOp.eval_toVB {w : Nat} (op : BinOp) (x y : VB.Expr w) (ρ : VB.Env) (μ : VB.Mems) :
    (op.toVB x y).eval ρ μ = op.eval (x.eval ρ μ) (y.eval ρ μ) := by
  cases op <;> rfl

theorem CmpOp.eval_toVB {w : Nat} (op : CmpOp) (x y : VB.Expr w) (ρ : VB.Env) (μ : VB.Mems) :
    (op.toVB x y).eval ρ μ = op.eval (x.eval ρ μ) (y.eval ρ μ) := by
  cases op <;>
    simp only [toVB, VB.Expr.eval, VB.CmpOp.eval, eval, Expr.cmpVal, ofBool_eq_ite, beq_iff_eq, bne_iff_ne,
      ne_eq] <;>
    split <;> simp_all

inductive Expr (V : Nat → Type) : Nat → Type where
  | const {w : Nat} (v : BitVec w) : Expr V w
  | var {w : Nat} (v : V w) : Expr V w
  | binop {w : Nat} (op : BinOp) (a b : Expr V w) : Expr V w
  | cmp {w : Nat} (op : CmpOp) (a b : Expr V w) : Expr V 1
  | mulWide {w : Nat} (a b : Expr V w) : Expr V (w + w)
  | notOp {w : Nat} (a : Expr V w) : Expr V w
  | slice {w : Nat} (e : Expr V w) (hi lo : Nat) : Expr V (sliceWidth hi lo)
  | concat {m n : Nat} (a : Expr V m) (b : Expr V n) : Expr V (m + n)
  | mux {w : Nat} (c : Expr V 1) (t e : Expr V w) : Expr V w
  | repeat_ {w : Nat} (n : Nat) (e : Expr V w) : Expr V (n * w)
  | sext {w : Nat} (e : Expr V w) (target : Nat) (h : w ≤ target) : Expr V target
  | zext {w : Nat} (e : Expr V w) (target : Nat) (h : w ≤ target) : Expr V target
  | dynSlice {w s : Nat} (arg : Expr V w) (idx : Expr V s) (selWidth : Nat) : Expr V selWidth
  | dynUpdate {w s lw : Nat} (arg : Expr V w) (idx : Expr V s) (val : Expr V lw) : Expr V w
  /-- word `index` of the packed array `memory` (words of `dw` bits) -/
  | aread {aw dw : Nat} {mw : Nat} (memory : V mw)
      (index : Expr V aw) : Expr V dw

namespace Expr

variable {V V' : Nat → Type}


def eval (σ : ∀ w, V w → BitVec w) : {w : Nat} → Expr V w → BitVec w
  | _, .const v => v
  | _, .var v => σ _ v
  | _, .binop op a b => binVal op (a.eval σ) (b.eval σ)
  | _, .cmp op a b => cmpVal op (a.eval σ) (b.eval σ)
  | _, .mulWide a b => (a.eval σ).zeroExtend (_ + _) * (b.eval σ).zeroExtend (_ + _)
  | _, .notOp a => ~~~ a.eval σ
  | _, .slice e hi lo => (e.eval σ).extractLsb' lo (sliceWidth hi lo)
  | _, .concat a b => BitVec.append (a.eval σ) (b.eval σ)
  | _, .mux c t e => if c.eval σ = 1#1 then t.eval σ else e.eval σ
  | _, .repeat_ n e => BitVec.cast (Nat.mul_comm _ _) (BitVec.replicate n (e.eval σ))
  | _, .sext e target _ => (e.eval σ).signExtend target
  | _, .zext e target _ => (e.eval σ).zeroExtend target
  | _, .dynSlice arg idx selWidth => (arg.eval σ).extractLsb' (idx.eval σ).toNat selWidth
  | _, .dynUpdate arg idx val => setSlice (arg.eval σ) (idx.eval σ).toNat (val.eval σ)
  | _, @aread _ aw dw mw memory index => Memory.readVal (mw := mw) (σ _ memory) (index.eval σ)

/-- Rename variables. -/
def map (g : ∀ w, V w → V' w) : {w : Nat} → Expr V w → Expr V' w
  | _, .const v => .const v
  | _, .var v => .var (g _ v)
  | _, .binop op a b => .binop op (a.map g) (b.map g)
  | _, .cmp op a b => .cmp op (a.map g) (b.map g)
  | _, .mulWide a b => .mulWide (a.map g) (b.map g)
  | _, .notOp a => .notOp (a.map g)
  | _, .slice e hi lo => .slice (e.map g) hi lo
  | _, .concat a b => .concat (a.map g) (b.map g)
  | _, .mux c t e => .mux (c.map g) (t.map g) (e.map g)
  | _, .repeat_ n e => .repeat_ n (e.map g)
  | _, .sext e target h => .sext (e.map g) target h
  | _, .zext e target h => .zext (e.map g) target h
  | _, .dynSlice arg idx selWidth => .dynSlice (arg.map g) (idx.map g) selWidth
  | _, .dynUpdate arg idx val => .dynUpdate (arg.map g) (idx.map g) (val.map g)
  | _, @aread _ aw dw mw memory index => .aread (mw := mw) (g _ memory) (index.map g)

theorem eval_map (g : ∀ w, V w → V' w) (σ : ∀ w, V' w → BitVec w) {w : Nat} (e : Expr V w) :
    (e.map g).eval σ = e.eval (fun w v => σ w (g w v)) := by
  induction e <;> simp_all [map, eval]

/-! ## Translation to `VB` -/

/-- `setSlice` as a `VB` expression. -/
def setSliceVB {w s lw : Nat} (x : VB.Expr w) (lo : VB.Expr s) (y : VB.Expr lw) : VB.Expr w :=
  .bin .or (.bin .and x (.un .not (.shift .shl (.const ((BitVec.allOnes lw).setWidth w)) lo)))
    (.shift .shl (.zext w y) lo)

/-- The `VB` expression this expression stands for: variable `v` is `VB`
    variable `vid w v`, and the array `v` read by `aread` is `VB` memory
    `mid w v` (one word per address). -/
def toVB (vid mid : ∀ w, V w → Nat) : {w : Nat} → Expr V w → VB.Expr w
  | _, .const v => .const v
  | w, .var v => .var (vid w v) w
  | _, .binop op a b => op.toVB (a.toVB vid mid) (b.toVB vid mid)
  | _, .cmp op a b => op.toVB (a.toVB vid mid) (b.toVB vid mid)
  | _, .mulWide (w := w) a b => .bin .mul (.zext (w + w) (a.toVB vid mid)) (.zext (w + w) (b.toVB vid mid))
  | _, .notOp a => .un .not (a.toVB vid mid)
  | _, .slice e hi lo => .extract lo (sliceWidth hi lo) (e.toVB vid mid)
  | _, .concat a b => .concat (a.toVB vid mid) (b.toVB vid mid)
  | _, .mux c t e => .mux (c.toVB vid mid) (t.toVB vid mid) (e.toVB vid mid)
  | _, .repeat_ (w := w) n e => .zext (n * w) (.repl n (e.toVB vid mid))
  | _, .sext e target _ => .sext target (e.toVB vid mid)
  | _, .zext e target _ => .zext target (e.toVB vid mid)
  | _, .dynSlice arg idx selWidth => .dynExtract selWidth (arg.toVB vid mid) (idx.toVB vid mid)
  | _, .dynUpdate arg idx val => setSliceVB (arg.toVB vid mid) (idx.toVB vid mid) (val.toVB vid mid)
  | _, @aread _ aw dw mw memory index => .mem (mid mw memory) dw (index.toVB vid mid)

theorem getLsbD_zero_iff (x : BitVec 1) : x.getLsbD 0 = true ↔ x = 1#1 := by
  constructor
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have : i = 0 := by omega
    subst this; simp [h]
  · rintro rfl; rfl

/-- **Translation preserves meaning**: when every `VB` variable holds the
    value of its typed variable and every `VB` memory word the corresponding
    word of its packed array, the translation evaluates to the value of the
    expression. -/
theorem eval_toVB (vid mid : ∀ w, V w → Nat) (σ : ∀ w, V w → BitVec w)
    (ρ : VB.Env) (μ : VB.Mems)
    (hv : ∀ w (v : V w), (ρ.getD (vid w v) (VB.Val.zero w)).get w = σ w v)
    (hm : ∀ aw dw mw (v : V mw) (i : BitVec aw),
      ((μ.getD (mid mw v) #[]).getD i.toNat (VB.Val.zero dw)).get dw =
        Memory.readVal (dw := dw) (σ mw v) i)
    {w : Nat} (e : Expr V w) : (e.toVB vid mid).eval ρ μ = e.eval σ := by
  induction e with
  | const v => rfl
  | var v => exact hv _ v
  | binop op a b iha ihb => simp only [toVB, BinOp.eval_toVB, iha, ihb, eval]
  | cmp op a b iha ihb => simp only [toVB, CmpOp.eval_toVB, iha, ihb, eval]
  | mulWide a b iha ihb => simp only [toVB, VB.Expr.eval, VB.BinOp.eval, iha, ihb, eval]
  | notOp a ih => simp only [toVB, VB.Expr.eval, VB.UnOp.eval, ih, eval]
  | slice e hi lo ih => simp only [toVB, VB.Expr.eval, ih, eval]
  | concat a b iha ihb => simp only [toVB, VB.Expr.eval, iha, ihb, eval]; rfl
  | mux c t e ihc iht ihe =>
    simp only [toVB, VB.Expr.eval, ihc, iht, ihe, eval]
    by_cases h : c.eval σ = 1#1
    · simp [h]
    · have : ¬ (c.eval σ).getLsbD 0 = true := fun h' => h ((getLsbD_zero_iff _).1 h')
      simp only [h, this, if_false, Bool.false_eq_true]
  | @repeat_ u n e ih =>
    simp only [toVB, VB.Expr.eval, ih, eval]
    apply BitVec.eq_of_toNat_eq
    have := (BitVec.replicate n (eval σ e)).isLt
    have h2 : 2 ^ (u * n) = 2 ^ (n * u) := by rw [Nat.mul_comm]
    rw [h2] at this
    simp [BitVec.toNat_setWidth, BitVec.toNat_cast, Nat.mod_eq_of_lt this]
  | sext e target h ih => simp only [toVB, VB.Expr.eval, ih, eval]
  | zext e target h ih => simp only [toVB, VB.Expr.eval, ih, eval]
  | dynSlice arg idx selWidth iha ihi => simp only [toVB, VB.Expr.eval, iha, ihi, eval]
  | dynUpdate arg idx val iha ihi ihv =>
    simp only [toVB, setSliceVB, VB.Expr.eval, VB.BinOp.eval, VB.UnOp.eval, VB.ShOp.eval, iha, ihi,
      ihv, eval, setSlice]
  | aread memory index ih => simp only [toVB, VB.Expr.eval, ih, eval]; exact hm _ _ _ memory _

/-- Variables an expression reads (with their widths), arrays included. -/
def reads : {w : Nat} → Expr V w → List (Σ w, V w)
  | _, .const _ => []
  | w, .var v => [⟨w, v⟩]
  | _, .binop _ a b | _, .cmp _ a b | _, .mulWide a b | _, .concat a b => a.reads ++ b.reads
  | _, .notOp a | _, .slice a _ _ | _, .repeat_ _ a | _, .sext a _ _ | _, .zext a _ _ => a.reads
  | _, .mux c t e => c.reads ++ t.reads ++ e.reads
  | _, .dynSlice a i _ => a.reads ++ i.reads
  | _, .dynUpdate a i v => a.reads ++ i.reads ++ v.reads
  | _, @aread _ _ _ mw m i => ⟨mw, m⟩ :: i.reads

end Expr

end XBlue
