-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import VB.Ops

/-!
# VB: the elaborated syntax of synthesizable SystemVerilog

This is the clean-room core of the SystemVerilog embedding. A source module
(`VB.Parse.SModule`) is elaborated (`VB.Elab`) into a `VB.Module` here, in
which

* every expression is indexed by its width (`Expr w`), so every width change
  of IEEE 1800-2017 §11.6–11.8 (operand extension, truncation at an
  assignment, part-selects) is an explicit node: `zext`, `sext`, `extract`,
  `dynExtract`;
* signedness is gone: a signed operation is a distinct operator (`sdiv`,
  `srem`, `slt`, `sle`, arithmetic shift, `sext`);
* variables and memories are numbered (`VarId`, `MemId`), with names kept
  only for emission;
* `case` is desugared into `if` chains;
* the continuous part (`assign`, `always_comb`, instance outputs) is a list
  of `CombItem`s in an evaluation order (a topological order of the
  combinational dependencies, see `VB.Sched`), and the clocked part is a
  list of `always_ff` bodies.

There is no time, no event queue and no `x`/`z`: values are two-state bit
vectors. See `VB/README.md`.
-/

namespace VB

/-- Index of a variable (port, net, or register) in `Module.vars`. -/
abbrev VarId := Nat
/-- Index of a memory (an unpacked array written by clocked blocks) in `Module.mems`. -/
abbrev MemId := Nat

/-- Width-indexed expressions. -/
inductive Expr : Nat → Type where
  | const {w : Nat} (v : BitVec w) : Expr w
  /-- a variable of declared width `w` -/
  | var (x : VarId) (w : Nat) : Expr w
  /-- word `addr` of memory `m` (words of width `w`); 0 when out of range -/
  | mem (m : MemId) (w : Nat) {a : Nat} (addr : Expr a) : Expr w
  | un {w : Nat} (op : UnOp) (e : Expr w) : Expr w
  | bin {w : Nat} (op : BinOp) (a b : Expr w) : Expr w
  | cmp {w : Nat} (op : CmpOp) (a b : Expr w) : Expr 1
  | red {w : Nat} (op : RedOp) (e : Expr w) : Expr 1
  /-- shift by an unsigned amount of any width -/
  | shift {w a : Nat} (op : ShOp) (e : Expr w) (n : Expr a) : Expr w
  | mux {w : Nat} (c : Expr 1) (t e : Expr w) : Expr w
  | concat {w v : Nat} (hi : Expr w) (lo : Expr v) : Expr (w + v)
  | repl {w : Nat} (n : Nat) (e : Expr w) : Expr (w * n)
  /-- zero-extend or truncate to `v` bits -/
  | zext {w : Nat} (v : Nat) (e : Expr w) : Expr v
  /-- sign-extend or truncate to `v` bits -/
  | sext {w : Nat} (v : Nat) (e : Expr w) : Expr v
  /-- bits `[lo, lo+v)`; bits past the operand are 0 -/
  | extract {w : Nat} (lo v : Nat) (e : Expr w) : Expr v
  /-- bits `[off, off+v)` for a run-time `off`; bits past the operand are 0 -/
  | dynExtract {w a : Nat} (v : Nat) (e : Expr w) (off : Expr a) : Expr v

/-- An expression together with its width. -/
structure AnyExpr where
  w : Nat
  e : Expr w

/-- An assignment target. -/
inductive LVal where
  /-- bits `[lo, lo+v)` of variable `x` (the whole variable when `lo = 0`
      and `v` is its width) -/
  | var (x : VarId) (lo v : Nat)
  /-- bits `[off, off+v)` of `x` for a run-time `off`; bits past `x` are dropped -/
  | dyn (x : VarId) (v : Nat) {a : Nat} (off : Expr a)
  /-- bits `[lo, lo+v)` of word `addr` of memory `m`; out-of-range words are dropped -/
  | mem (m : MemId) {a : Nat} (addr : Expr a) (lo v : Nat)

def LVal.width : LVal → Nat
  | .var _ _ v => v
  | .dyn _ v _ => v
  | .mem _ _ _ v => v

/-- Procedural statements (`case` is elaborated into `ite`). -/
inductive Stmt where
  | skip
  | seq (a b : Stmt)
  | ite (c : Expr 1) (t e : Stmt)
  /-- `lv = e` (`nb = false`) or `lv <= e` (`nb = true`); `w = lv.width` -/
  | assign (nb : Bool) (lv : LVal) {w : Nat} (e : Expr w)

/-- A combinational item, evaluated in the order of `Module.comb`. -/
inductive CombItem where
  /-- continuous assignment -/
  | assign (lv : LVal) {w : Nat} (e : Expr w)
  /-- `always_comb`: the variables in `writes` start at 0, then `body`
      runs with blocking assignments -/
  | proc (writes : List VarId) (body : Stmt)
  /-- output port `j` of instance `k` drives `lv` -/
  | instOut (k : Nat) (j : Nat) (lv : LVal)

/-- An `always_ff @(posedge clock)` block. Every clocked block is taken to
    be driven by the one global clock; `clock` is kept for emission. -/
structure SeqBlock where
  clock : String
  body : Stmt

structure VarDecl where
  name : String
  width : Nat
  /-- a register: written by a clocked block, part of the state -/
  isState : Bool := false
  /-- declaration initializer of a register (its initial value) -/
  init : Option Nat := none
  deriving Repr, Inhabited, BEq

structure MemDecl where
  name : String
  width : Nat
  depth : Nat
  deriving Repr, Inhabited, BEq

/-- A module instance. `ins[i]` is the value of the child's input port `i`
    (already of the port's width); `outs[j]` is where output `j` goes
    (also listed as a `CombItem.instOut`). -/
structure Inst where
  name : String
  module : String
  ins : Array AnyExpr
  outs : Array (Option LVal)

structure Module where
  name : String
  vars : Array VarDecl
  mems : Array MemDecl := #[]
  inputs : Array VarId
  outputs : Array VarId
  insts : Array Inst := #[]
  comb : Array CombItem
  seq : Array SeqBlock := #[]
  /-- for each output port, the input ports it depends on combinationally
      (sorted); computed by `VB.Sched` -/
  outDeps : Array (Array Nat) := #[]
  /-- notes from elaboration (approximations such as an asynchronous reset
      taken as synchronous) -/
  notes : Array String := #[]

/-- A design: modules looked up by (specialized) name. -/
structure Design where
  mods : Array Module

def Design.find? (d : Design) (n : String) : Option Module :=
  d.mods.find? (·.name == n)

instance : Inhabited AnyExpr := ⟨⟨0, .const 0#0⟩⟩
instance : Inhabited LVal := ⟨.var 0 0 0⟩
instance : Inhabited Stmt := ⟨.skip⟩
instance : Inhabited CombItem := ⟨.proc [] .skip⟩
instance : Inhabited SeqBlock := ⟨⟨"", .skip⟩⟩
instance : Inhabited Inst := ⟨⟨"", "", #[], #[]⟩⟩
instance : Inhabited Module := ⟨{ name := "", vars := #[], inputs := #[], outputs := #[], comb := #[] }⟩

/-! ## Variables read and written (for scheduling and flattening) -/

def Expr.reads : {w : Nat} → Expr w → List VarId
  | _, .const _ => []
  | _, .var x _ => [x]
  | _, .mem _ _ a => a.reads
  | _, .un _ e => e.reads
  | _, .bin _ a b => a.reads ++ b.reads
  | _, .cmp _ a b => a.reads ++ b.reads
  | _, .red _ e => e.reads
  | _, .shift _ e n => e.reads ++ n.reads
  | _, .mux c t e => c.reads ++ t.reads ++ e.reads
  | _, .concat a b => a.reads ++ b.reads
  | _, .repl _ e => e.reads
  | _, .zext _ e => e.reads
  | _, .sext _ e => e.reads
  | _, .extract _ _ e => e.reads
  | _, .dynExtract _ e o => e.reads ++ o.reads

/-- Variables an assignment target reads (its index expressions). -/
def LVal.reads : LVal → List VarId
  | .var _ _ _ => []
  | .dyn _ _ o => o.reads
  | .mem _ a _ _ => a.reads

def LVal.target : LVal → Option VarId
  | .var x _ _ => some x
  | .dyn x _ _ => some x
  | .mem _ _ _ _ => none

def Stmt.reads : Stmt → List VarId
  | .skip => []
  | .seq a b => a.reads ++ b.reads
  | .ite c t e => c.reads ++ t.reads ++ e.reads
  | .assign _ lv e => lv.reads ++ e.reads

def Stmt.writes : Stmt → List VarId
  | .skip => []
  | .seq a b => a.writes ++ b.writes
  | .ite _ t e => t.writes ++ e.writes
  | .assign _ lv _ => lv.target.toList

/-! ## Renaming (used by flattening) -/

def Expr.rename (fv : VarId → VarId) (fm : MemId → MemId) : {w : Nat} → Expr w → Expr w
  | _, .const v => .const v
  | _, .var x w => .var (fv x) w
  | _, .mem m w a => .mem (fm m) w (a.rename fv fm)
  | _, .un op e => .un op (e.rename fv fm)
  | _, .bin op a b => .bin op (a.rename fv fm) (b.rename fv fm)
  | _, .cmp op a b => .cmp op (a.rename fv fm) (b.rename fv fm)
  | _, .red op e => .red op (e.rename fv fm)
  | _, .shift op e n => .shift op (e.rename fv fm) (n.rename fv fm)
  | _, .mux c t e => .mux (c.rename fv fm) (t.rename fv fm) (e.rename fv fm)
  | _, .concat a b => .concat (a.rename fv fm) (b.rename fv fm)
  | _, .repl n e => .repl n (e.rename fv fm)
  | _, .zext v e => .zext v (e.rename fv fm)
  | _, .sext v e => .sext v (e.rename fv fm)
  | _, .extract lo v e => .extract lo v (e.rename fv fm)
  | _, .dynExtract v e o => .dynExtract v (e.rename fv fm) (o.rename fv fm)

def LVal.rename (fv : VarId → VarId) (fm : MemId → MemId) : LVal → LVal
  | .var x lo v => .var (fv x) lo v
  | .dyn x v o => .dyn (fv x) v (o.rename fv fm)
  | .mem m a lo v => .mem (fm m) (a.rename fv fm) lo v

def Stmt.rename (fv : VarId → VarId) (fm : MemId → MemId) : Stmt → Stmt
  | .skip => .skip
  | .seq a b => .seq (a.rename fv fm) (b.rename fv fm)
  | .ite c t e => .ite (c.rename fv fm) (t.rename fv fm) (e.rename fv fm)
  | .assign nb lv e => .assign nb (lv.rename fv fm) (e.rename fv fm)

/-- Size of an expression (number of nodes), for statistics. -/
def Expr.size : {w : Nat} → Expr w → Nat
  | _, .const _ => 1
  | _, .var _ _ => 1
  | _, .mem _ _ a => a.size + 1
  | _, .un _ e => e.size + 1
  | _, .bin _ a b => a.size + b.size + 1
  | _, .cmp _ a b => a.size + b.size + 1
  | _, .red _ e => e.size + 1
  | _, .shift _ e n => e.size + n.size + 1
  | _, .mux c t e => c.size + t.size + e.size + 1
  | _, .concat a b => a.size + b.size + 1
  | _, .repl _ e => e.size + 1
  | _, .zext _ e => e.size + 1
  | _, .sext _ e => e.size + 1
  | _, .extract _ _ e => e.size + 1
  | _, .dynExtract _ e o => e.size + o.size + 1

end VB
