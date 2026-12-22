-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import XBlue.Lower.Fast
import VB.Proof.ExprEq
import Std.Data.HashMap

namespace XBlue.MemoTranslate

private theorem eqSelf {w} (e : VB.Expr w) : VB.eqA e e = true := by
  induction e <;> simp_all [VB.eqA]

variable {V : Nat → Type} (vid mid : ∀ w, V w → Nat)
abbrev Value {w} (e : Expr V w) := {v : VB.Expr w // v = e.toVB vid mid}

structure Entry where
  width : Nat
  source : Expr V width
  value : Value vid mid source

abbrev Cache := Std.HashMap USize (Entry vid mid)

/-- The address chooses a bucket. Each hit is justified by equality with direct translation. -/
def lookup {w} (e : Expr V w) (entry : Entry vid mid) : Option (Value vid mid e) :=
  match entry with
  | ⟨v, src, out⟩ => if hv : v = w then
      by
        subst v
        let check := fun _ : Unit => VB.eqA out.val (e.toVB vid mid)
        exact if h : withPtrEq src e check (by intro eq; subst e; simp [check, out.property, eqSelf]) then
          some ⟨out.val, eq_of_heq (VB.eqA_sound _ _ h).2⟩
        else none
    else none

abbrev Build (σ R α : Type) := σ → (α → σ → R) → R
instance {σ R} : Monad (Build σ R) where
  pure x := fun s k => k x s
  bind action next := fun s k => action s fun x s' => next x s' k

variable {R : Type} [Subsingleton R]
def cached {w} (e : Expr V w) (compute : Build (Cache vid mid) R (Value vid mid e)) :
    Build (Cache vid mid) R (Value vid mid e) := fun cache k =>
  withPtrAddr e (fun key =>
    match cache[key]? >>= lookup vid mid e with
    | some v => k v cache
    | none => compute cache fun v next => k v (next.insert key ⟨w, e, v⟩))
    (fun _ _ => Subsingleton.elim ..)

def translate {w : Nat} (e : Expr V w) : Build (Cache vid mid) R (Value vid mid e) :=
  cached vid mid e <| match e with
  | .const v => pure ⟨.const v, rfl⟩
  | .var v => pure ⟨.var (vid _ v) _, rfl⟩
  | .binop op a b => do
    let aOut ← translate a
    let bOut ← translate b
    pure ⟨op.toVB aOut.val bOut.val, by simp only [Expr.toVB, aOut.property, bOut.property]⟩
  | .cmp op a b => do
    let aOut ← translate a
    let bOut ← translate b
    pure ⟨op.toVB aOut.val bOut.val, by simp only [Expr.toVB, aOut.property, bOut.property]⟩
  | .mulWide (w := w) a b => do
    let aOut ← translate a
    let bOut ← translate b
    pure ⟨.bin .mul (.zext (w + w) aOut.val) (.zext (w + w) bOut.val), by simp only [Expr.toVB, aOut.property, bOut.property]⟩
  | .notOp a => do
    let aOut ← translate a
    pure ⟨.un .not aOut.val, by simp only [Expr.toVB, aOut.property]⟩
  | .slice e hi lo => do
    let eOut ← translate e
    pure ⟨.extract lo (sliceWidth hi lo) eOut.val, by simp only [Expr.toVB, eOut.property]⟩
  | .concat a b => do
    let aOut ← translate a
    let bOut ← translate b
    pure ⟨.concat aOut.val bOut.val, by simp only [Expr.toVB, aOut.property, bOut.property]⟩
  | .mux c t e => do
    let cOut ← translate c
    let tOut ← translate t
    let eOut ← translate e
    pure ⟨.mux cOut.val tOut.val eOut.val, by simp only [Expr.toVB, cOut.property, tOut.property, eOut.property]⟩
  | .repeat_ (w := w) n e => do
    let eOut ← translate e
    pure ⟨.zext (n * w) (.repl n eOut.val), by simp only [Expr.toVB, eOut.property]⟩
  | .sext e target _ => do
    let eOut ← translate e
    pure ⟨.sext target eOut.val, by simp only [Expr.toVB, eOut.property]⟩
  | .zext e target _ => do
    let eOut ← translate e
    pure ⟨.zext target eOut.val, by simp only [Expr.toVB, eOut.property]⟩
  | .dynSlice arg idx selWidth => do
    let argOut ← translate arg
    let idxOut ← translate idx
    pure ⟨.dynExtract selWidth argOut.val idxOut.val, by simp only [Expr.toVB, argOut.property, idxOut.property]⟩
  | .dynUpdate arg idx val => do
    let argOut ← translate arg
    let idxOut ← translate idx
    let valOut ← translate val
    pure ⟨Expr.setSliceVB argOut.val idxOut.val valOut.val, by simp only [Expr.toVB, argOut.property, idxOut.property, valOut.property]⟩
  | @Expr.aread _ aw dw mw memory index => do
    let indexOut ← translate index
    pure ⟨.mem (mid mw memory) dw indexOut.val, by simp only [Expr.toVB, indexOut.property]⟩

def checked {w} (e : Expr V w) : Value vid mid e :=
  letI : Subsingleton (Value vid mid e) := ⟨fun x y => Subtype.ext (x.property.trans y.property.symm)⟩
  translate vid mid e {} fun v _ => v

/-- The independent reference builds the same AST with shared immutable nodes. -/
def reference {S : Sig} (d : Design S) (name : String) : VB.Module :=
  Lower.assemble d name <| Lower.Fast.body d <|
    Id.run (Lower.Fast.sched (M := Id) (fun e ν => pure (checked ν.vid Lower.Fast.mid e).val)
      d d.sched (Lower.Fast.init S) ⟨[], [], 0⟩)

@[csimp] theorem reference_impl : @Lower.lowerFast = @reference := by
  funext S d name
  simp only [reference, Lower.lowerFast, (checked _ _ _).property]

end XBlue.MemoTranslate
