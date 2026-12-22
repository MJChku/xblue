-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

/-!
# VB operators and their meaning

The operator vocabulary of VB expressions, with its bit-vector meaning. This
file depends on nothing but Lean core, so that other expression languages
(XBlue's rule expressions) can share the operators and their meaning without
the rest of the embedding.
-/

namespace VB

inductive UnOp where
  | not | neg
  deriving Repr, BEq, DecidableEq, Inhabited

inductive RedOp where
  | and | or | xor
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Same-width binary operators. `udiv`/`umod`/`sdiv`/`srem` yield 0 for a
    zero divisor (as Verilator does; IEEE 1800 gives `x`). -/
inductive BinOp where
  | add | sub | mul | udiv | umod | sdiv | srem | and | or | xor
  deriving Repr, BEq, DecidableEq, Inhabited

inductive CmpOp where
  | eq | ne | ult | ule | slt | sle
  deriving Repr, BEq, DecidableEq, Inhabited

inductive ShOp where
  | shl | lshr | ashr
  deriving Repr, BEq, DecidableEq, Inhabited

/-! ## Operators -/

def UnOp.eval {w : Nat} : UnOp → BitVec w → BitVec w
  | .not, a => ~~~a
  | .neg, a => -a

def BinOp.eval {w : Nat} : BinOp → BitVec w → BitVec w → BitVec w
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .udiv, a, b => if b = 0 then 0 else a.udiv b
  | .umod, a, b => if b = 0 then 0 else a.umod b
  | .sdiv, a, b => if b = 0 then 0 else a.sdiv b
  | .srem, a, b => if b = 0 then 0 else a.srem b
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b

def CmpOp.eval {w : Nat} : CmpOp → BitVec w → BitVec w → BitVec 1
  | .eq, a, b => BitVec.ofBool (a == b)
  | .ne, a, b => BitVec.ofBool (a != b)
  | .ult, a, b => BitVec.ofBool (a.ult b)
  | .ule, a, b => BitVec.ofBool (a.ule b)
  | .slt, a, b => BitVec.ofBool (a.slt b)
  | .sle, a, b => BitVec.ofBool (a.sle b)

/-- Parity of the low `n` bits. -/
def parity (x : Nat) : Nat → Bool
  | 0 => false
  | n + 1 => x.testBit n ^^ parity x n

def RedOp.eval {w : Nat} : RedOp → BitVec w → BitVec 1
  | .and, a => BitVec.ofBool (a == BitVec.allOnes w)
  | .or, a => BitVec.ofBool (a != 0)
  | .xor, a => BitVec.ofBool (parity a.toNat w)

def ShOp.eval {w : Nat} : ShOp → BitVec w → Nat → BitVec w
  | .shl, a, n => a <<< n
  | .lshr, a, n => a >>> n
  | .ashr, a, n => a.sshiftRight n

end VB
