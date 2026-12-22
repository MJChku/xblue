-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

/-!
# Syntax tree of firtool's Verilog subset (issue #37)

What `VB.Parse.parseFile` produces and `VB.Parse.Elab` consumes. It is
the subset of SystemVerilog that CIRCT `firtool` emits: ANSI-port modules, `wire`/`reg`/`logic` declarations (packed
vectors, one level of packed arrays, unpacked memories), continuous
`assign`, `always @(posedge c [or posedge r])` with `begin`/`if`/`case` and
nonblocking `<=`, module instances (with `#(...)` parameter values), and
concurrent assertions (kept as text). The clean-room `VB` copy adds
`always_ff @(...)`, `always_comb`/`always @*`, and size casts `N'(e)` (as
`call "$cast" [N, e]`), which `VB.Emit` produces. No widths or signedness are resolved
here; that is elaboration's job.
-/

namespace VB.Parse

inductive SUnOp where
  | plus | neg | not | lnot
  | redAnd | redNand | redOr | redNor | redXor | redXnor
  deriving Repr, BEq, Inhabited

inductive SBinOp where
  | add | sub | mul | div | mod
  | and | or | xor | xnor
  | shl | shr | ashl | ashr
  | lt | le | gt | ge | eq | ne | ceq | cne
  | land | lor
  deriving Repr, BEq, Inhabited

/-- A literal: `size` is `none` for an unsized literal (`12`, `'h3`).
    `xmask` has a 1 for every bit written `x`/`z`/`?`. -/
structure Literal where
  size : Option Nat
  signed : Bool
  value : Nat
  xmask : Nat := 0
  deriving Repr, BEq, Inhabited

inductive SExpr where
  | lit (l : Literal)
  /-- unbased unsized `'0` / `'1` -/
  | fill (one : Bool)
  | ident (name : String)
  /-- `e[i]`: bit-select, element of a packed array, or memory word -/
  | index (e : SExpr) (i : SExpr)
  /-- `e[hi:lo]` -/
  | range (e : SExpr) (hi lo : SExpr)
  /-- `e[base +: w]` (`up`) or `e[base -: w]` -/
  | indexed (e : SExpr) (base : SExpr) (w : SExpr) (up : Bool)
  | unary (op : SUnOp) (e : SExpr)
  | binary (op : SBinOp) (a b : SExpr)
  | cond (c t e : SExpr)
  | concat (es : List SExpr)
  | repl (n : SExpr) (es : List SExpr)
  /-- `$signed(e)`, `$unsigned(e)`, … -/
  | call (name : String) (args : List SExpr)
  /-- assignment pattern `'{a, b, …}` (first element is the highest index) -/
  | pattern (es : List SExpr)
  deriving Repr, BEq, Inhabited

/-- A packed or unpacked range `[msb:lsb]`, as constant expressions. -/
structure Range where
  msb : SExpr
  lsb : SExpr
  deriving Repr, Inhabited

inductive SDir where
  | input | output | inout
  deriving Repr, BEq, Inhabited

structure PortDecl where
  dir : SDir
  /-- `reg`/`wire`/`logic`, or `""` -/
  kind : String
  signed : Bool
  packed : List Range
  name : String
  line : Nat
  deriving Repr, Inhabited

inductive SStmt where
  | block (ss : List SStmt)
  | ifElse (c : SExpr) (t : SStmt) (e : Option SStmt)
  /-- `case (e)`; each item lists its labels (`[]` for `default`) -/
  | case (e : SExpr) (items : List (List SExpr × SStmt))
  /-- `lhs <= rhs` (`blocking = false`) or `lhs = rhs` -/
  | assign (lhs : SExpr) (rhs : SExpr) (blocking : Bool)
  | empty
  /-- the line of the statement that follows -/
  | at (line : Nat) (s : SStmt)
  deriving Repr, Inhabited

inductive Edge where
  | posedge | negedge
  deriving Repr, BEq, Inhabited

/-- A port connection `.formal(actual)`; `actual = none` for `.formal()`. -/
structure Conn where
  formal : String
  actual : Option SExpr
  deriving Repr, Inhabited

inductive SItem where
  /-- `wire`/`reg`/`logic` declaration of one name -/
  | decl (kind : String) (signed : Bool) (packed : List Range) (name : String)
      (unpacked : List Range) (init : Option SExpr)
  | assign (lhs : SExpr) (rhs : SExpr)
  | always (events : List (Edge × String)) (body : SStmt)
  /-- `always_comb body` (also `always @*` / `always @(*)`) -/
  | alwaysComb (body : SStmt)
  | inst (module : String) (params : List (String × SExpr)) (name : String) (conns : List Conn)
  /-- concurrent assertion/assumption/cover, kept as text -/
  | monitor (text : String)
  /-- `parameter`/`localparam NAME = value` -/
  | param (name : String) (value : SExpr)
  deriving Repr, Inhabited

structure SModule where
  name : String
  /-- header parameters `#(parameter X = v, …)` with defaults -/
  params : List (String × Option Range × SExpr)
  ports : List PortDecl
  items : List (Nat × SItem)
  line : Nat
  deriving Repr, Inhabited

end VB.Parse
