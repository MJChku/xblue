-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Std.Data.HashMap
import XBlue.Core.Rule
/-
  The register-order lint for ports of Bluespec designs.

  A Bluespec register read always sees the value at the start of the cycle;
  bsc only orders a writer of `r` before a reader of `r` when the two rules
  can never fire together. In an XBlue `≫` chain the reader would see the
  writer's value (that is how a CReg/EHR is modelled), so such a pair must
  either read a start-of-cycle copy or be reordered. `hazards d ehr` lists
  every (reader, register, earlier writer) in schedule order, except for the
  registers `ehr` accepts (the ones meant to forward, like CRegs).
-/

namespace XBlue.Examples.CcNoc

def hnames {ws : List Nat} : XBlue.HList (fun _ => String) ws → List String
  | .nil => []
  | .cons x xs => x :: hnames xs

/-- Registers an expression reads, by index. -/
def regReads {S : XBlue.Sig} : {w : Nat} → XBlue.RExpr S w → List Nat
  | _, .const _ => []
  | _, .var (.reg m) => [m.idx]
  | _, .var _ => []
  | _, .binop _ a b => regReads a ++ regReads b
  | _, .cmp _ a b => regReads a ++ regReads b
  | _, .mulWide a b => regReads a ++ regReads b
  | _, .notOp a => regReads a
  | _, .slice e _ _ => regReads e
  | _, .concat a b => regReads a ++ regReads b
  | _, .mux c t e => regReads c ++ regReads t ++ regReads e
  | _, .repeat_ _ e => regReads e
  | _, .sext e _ _ => regReads e
  | _, .zext e _ _ => regReads e
  | _, .dynSlice a i _ => regReads a ++ regReads i
  | _, .dynUpdate a i v => regReads a ++ regReads i ++ regReads v
  | _, .aread _ i => regReads i

def rulesOf {S : XBlue.Sig} : XBlue.Sched S → List (String × XBlue.Action S)
  | .skip => []
  | .rule n a => [(n, a)]
  | .seq a b => rulesOf a ++ rulesOf b
  | .par a b => rulesOf a ++ rulesOf b

/-- Reads of a value written to register `r`, not counting the copies of
    `r` itself that keep it unchanged (`if` writes `c ? v : r`, a range
    write `{r[..], v, r[..]}`). -/
def writeReads {S : XBlue.Sig} (r : Nat) : {w : Nat} → XBlue.RExpr S w → List Nat
  | _, .var (.reg m) => if m.idx == r then [] else [m.idx]
  | _, .slice (.var (.reg m)) _ _ => if m.idx == r then [] else [m.idx]
  | _, .mux c t e => regReads c ++ writeReads r t ++ writeReads r e
  | _, .concat a b => writeReads r a ++ writeReads r b
  | _, e => regReads e

def actionReads {S : XBlue.Sig} (a : XBlue.Action S) : List Nat :=
  regReads a.guard ++ a.writes.foldr (fun wr acc => (match wr.dst with
    | .reg m => writeReads m.idx wr.val
    | .wire _ => regReads wr.val) ++ acc) [] ++
    a.arrayWrites.foldr (fun wr acc => regReads wr.en ++ regReads wr.idx ++ regReads wr.data ++ acc) []

def actionRegWrites {S : XBlue.Sig} (a : XBlue.Action S) : List Nat :=
  a.writes.filterMap fun wr => match wr.dst with
    | .reg m => some m.idx
    | .wire _ => none

/-- Every (reader, register, earlier writer) of the schedule, except
    registers `ehr` accepts and a rule reading what it writes itself. -/
def hazards {S : XBlue.Sig} (d : XBlue.Design S) (ehr : String → Bool := fun _ => false) :
    List (String × String × String) := Id.run do
  let names := hnames d.regNames
  let mut written : Std.HashMap Nat String := {}
  let mut out : List (String × String × String) := []
  for (n, a) in rulesOf d.sched do
    for r in (actionReads a).eraseDups do
      if let some w := written[r]? then
        let rn := names.getD r "?"
        if !ehr rn then out := (n, rn, w) :: out
    for r in actionRegWrites a do
      if !written.contains r then written := written.insert r n
  return out.reverse

end XBlue.Examples.CcNoc
