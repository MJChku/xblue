-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import XBlue.BSV
open XBlue

/-
  Operators the XBlue front end does not spell, as Lean functions on rule
  expressions (a call `f(x)` to an undeclared name is a Lean call). They are
  single expression nodes, so they print as the SystemVerilog operator.

  * `orR(x)`, `andR(x)`        — reduction or / and (`|x`, `&x`)
  * `shr(a, b)`, `sra(a, b)`   — logical / arithmetic right shift (`b` has a's width)
  * `slt sle sgt sge`          — signed comparisons; `ugt uge ule` unsigned ones
  * `mulWide(a, b)`            — the full product of two w-bit values (2w bits)

  And one HardFloat structure shared by every family here:

  * `RawFloat#(e, s)` — HardFloat's `RawFloat(expWidth, sigWidth)`: flags, a
    signed exponent of e + 2 bits and a significand of s + 1 bits.
-/

namespace Examples.Boom.FPU

variable {S : XBlue.Sig}

def orR {w : Nat} (x : XBlue.RExpr S w) : XBlue.RExpr S 1 := .cmp .ne x (.const 0)
def andR {w : Nat} (x : XBlue.RExpr S w) : XBlue.RExpr S 1 := .cmp .eq (.notOp x) (.const 0)
def shr {w : Nat} (a b : XBlue.RExpr S w) : XBlue.RExpr S w := .binop .shr a b
def sra {w : Nat} (a b : XBlue.RExpr S w) : XBlue.RExpr S w := .binop .ashr a b
def slt {w : Nat} (a b : XBlue.RExpr S w) : XBlue.RExpr S 1 := .cmp .slt a b
def sle {w : Nat} (a b : XBlue.RExpr S w) : XBlue.RExpr S 1 := .cmp .sle a b
def sgt {w : Nat} (a b : XBlue.RExpr S w) : XBlue.RExpr S 1 := .cmp .sgt a b
def sge {w : Nat} (a b : XBlue.RExpr S w) : XBlue.RExpr S 1 := .cmp .sge a b
def ugt {w : Nat} (a b : XBlue.RExpr S w) : XBlue.RExpr S 1 := .cmp .ugt a b
def uge {w : Nat} (a b : XBlue.RExpr S w) : XBlue.RExpr S 1 := .cmp .uge a b
def ule {w : Nat} (a b : XBlue.RExpr S w) : XBlue.RExpr S 1 := .cmp .ule a b
def mulWide {w : Nat} (a b : XBlue.RExpr S w) : XBlue.RExpr S (w + w) := .mulWide a b

/-- Any expression as one bit (a 1-bit slice already is one). -/
def bit1 {w : Nat} (x : XBlue.RExpr S w) : XBlue.RExpr S 1 :=
  if h : w = 1 then h ▸ x else .const 0

/-- A compile-time `Integer` argument: the front end passes it as a literal. -/
def natOf {w : Nat} : XBlue.RExpr S w → Nat
  | .const v => v.toNat
  | .binop .add a b => natOf a + natOf b
  | .binop .sub a b => natOf a - natOf b
  | .binop .mul a b => natOf a * natOf b
  | .binop .shr a b => natOf a >>> natOf b
  | .binop .and a b => natOf a &&& natOf b
  | .notOp a => 2 ^ w - 1 - natOf a
  | _ => 0

/-- Bits, bit 0 first, zero-padded or cut to `w`. -/
def fitBits (w : Nat) (bits : List (XBlue.RExpr S 1)) : List (XBlue.RExpr S 1) :=
  (bits ++ List.replicate w (XBlue.Expr.const 0)).take w

/-- HardFloat's `lowMask(in, topBound, bottomBound)`, bit 0 first: with
    N = 2^width(in), bit j is set when in > bottom + j (top > bottom), or
    in < bottom - j (top < bottom). Wide inputs split on the top bit and
    the base case reverses a slice of an arithmetic shift of a constant,
    exactly as HardFloat builds it. -/
def lowMaskBits : (fuel : Nat) → {n : Nat} → XBlue.RExpr S n → Nat → Nat → List (XBlue.RExpr S 1)
  | 0, _, _, _, _ => []
  | fuel + 1, n, x, top, bottom =>
    let N := 2 ^ n
    if top < bottom then lowMaskBits fuel (.notOp x) (N - 1 - top) (N - 1 - bottom)
    else if N > 64 then
      let mid := N / 2
      let msb := bit1 (.slice x (n - 1) (n - 1))
      let lsbs := XBlue.Expr.slice x (n - 2) 0
      if mid < top then
        if mid ≤ bottom then
          (lowMaskBits fuel lsbs (top - mid) (bottom - mid)).map fun b => .binop .and msb b
        else
          (lowMaskBits fuel lsbs mid bottom).map (fun b => .binop .or msb b) ++
            (lowMaskBits fuel lsbs (top - mid) 0).map fun b => .binop .and msb b
      else
        (lowMaskBits fuel lsbs top bottom).map fun b => .binop .or msb b
    else if h : n ≤ N + 1 then
      let shift : XBlue.RExpr S (N + 1) :=
        .binop .ashr (.const (BitVec.ofNat (N + 1) (2 ^ N))) (.zext x (N + 1) h)
      (List.range (top - bottom)).map fun j => bit1 (.slice shift (N - 1 - bottom - j) (N - 1 - bottom - j))
    else []

/-- Bits, bit 0 first, as one value. -/
def packBits : (bits : List (XBlue.RExpr S 1)) → XBlue.RExpr S bits.length
  | [] => .const 0
  | [b] => b
  | b :: c :: bs => .concat (packBits (c :: bs)) b

/-- `lowMask(in, top, bottom)` at the width the context asks for (|top - bottom|, or zero-extended
    as Chisel does when it is combined with something wider). Bounds may be
    constant expressions such as `s >> 2`. -/
def lowMask {n w : Nat} (x : XBlue.RExpr S n) (top bottom : XBlue.RExpr S 64) : XBlue.RExpr S w :=
  let bits := fitBits w (lowMaskBits (n + 2) x (natOf top) (natOf bottom))
  if h : bits.length = w then h ▸ packBits bits else .const 0

/-- The low bits of `x`, at the width the context asks for (Bluespec's `truncate`). -/
def truncate {n w : Nat} (x : XBlue.RExpr S n) : XBlue.RExpr S w :=
  if h : w ≤ n ∧ 0 < w then
    have : sliceWidth (w - 1) 0 = w := by unfold sliceWidth; omega
    this ▸ (XBlue.Expr.slice x (w - 1) 0)
  else .const 0

/-- One bit of `x`, by a static index. -/
def bitAt {n : Nat} (x : XBlue.RExpr S n) (i : Nat) : XBlue.RExpr S 1 := bit1 (.slice x i i)

/-- HardFloat's `orReduceBy2`/`orReduceBy4`: the or of each group of `k` bits,
    the last group taking what is left, at the width the context asks for. -/
def orReduceBy {n w : Nat} (k : Nat) (x : XBlue.RExpr S n) : XBlue.RExpr S w :=
  let groups := (n + k - 1) / k
  let bits := (List.range groups).map fun g =>
    let hi := if g + 1 = groups then n - 1 else g * k + k - 1
    orR (XBlue.Expr.slice x hi (g * k))
  let bits := fitBits w bits
  if h : bits.length = w then h ▸ packBits bits else .const 0
def orReduceBy2 {n w : Nat} (x : XBlue.RExpr S n) : XBlue.RExpr S w := orReduceBy 2 x
def orReduceBy4 {n w : Nat} (x : XBlue.RExpr S n) : XBlue.RExpr S w := orReduceBy 4 x

/-- HardFloat's `countLeadingZeros`: Chisel's PriorityEncoder over the bits
    from the top, a chain of muxes giving n - 1 when no bit above bit 0 is set. -/
def countLeadingZeros {n w : Nat} (x : XBlue.RExpr S n) : XBlue.RExpr S w :=
  (List.range (n - 1)).foldr (fun i acc => .mux (bitAt x (n - 1 - i)) (.const (BitVec.ofNat w i)) acc)
    (.const (BitVec.ofNat w (n - 1)))

-- HardFloat's RawFloat(expWidth, sigWidth)
xblue typedef struct {
  Bool isNaN; Bool isInf; Bool isZero; Bool sign;
  Bit#(TAdd#(e, 2)) sExp; Bit#(TAdd#(s, 1)) sig;
} RawFloat#(numeric type e, numeric type s);

end Examples.Boom.FPU
