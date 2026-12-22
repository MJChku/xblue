-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

/-
  XBlue.BSV — write a rule design in XBlue, a Bluespec-style syntax.

      xblue module mkCounter;
        input Bool reset;
        Reg#(Bit#(4)) count <- mkReg(0);
        Bool full = count == 15;
        method Bool io_full = full;
        rule tick (!full);
          count <= count + 1;
        endrule
        rule clear (reset);
          count <= 0;
        endrule
        schedule tick ≫ clear;
      endmodule

  The block elaborates to the ordinary rule layer: `mkCounter.signature`, one
  `Mem` per register, wire, input and array, `mkCounter.rules.<name> : Action`,
  `mkCounter.interfaces`, `mkCounter.schedule`, and `mkCounter.design`.
  Nothing new enters the semantics; proofs about the generated design are
  proofs about rules. (`bsv` is still accepted in place of `xblue`.)

  Supported: `Reg#`/`mkReg`/`mkRegU`, `Wire#`/`mkDWire`,
  `RegFile#`/`mkRegFileFull` with `.sub`/`.upd`, `typedef struct`, `Bool`,
  `Bit#(n)`, `Vector#(n, T)`, `Integer`, sized literals (`6'd0`), value
  declarations, `function`, `rule … endrule`, `let`, `if`/`else`,
  `begin`/`end`, `for` loops over `Integer`, the C operators, `{a, b}`
  concatenation, `x[hi:lo]` and `x[i]`.

  Types. A width is a number, an `Integer` or numeric parameter in scope, or
  `TAdd#/TSub#/TMul#/TDiv#/TMax#/TMin#/TLog#/TExp#(…)` (`TDiv` rounds up,
  `TLog` is ceiling log2), as in `Bit#(TLog#(entries))`. Struct members may
  be structs or vectors themselves. A struct may take numeric parameters:

      xblue typedef struct { Bit#(d) data; Bit#(TDiv#(d,8)) mask; … }
        TLBundleA#(numeric type a, numeric type d, …);
      xblue typedef TLBundleA#(32, 64, 3, 4) TileA;     -- an alias

  Each use `TLBundleA#(32, 64, 3, 4)` is one struct; an alias also names it
  for struct literals (`TileA { opcode: 4, … }`). `Vector#(n, T)` holds n
  elements with element 0 at bit 0: `v[i]` selects one (a static index is a
  slice, a dynamic one a choice by value), `v[i].f` a field of it, and
  `vec(e0, e1, …)` builds one (as does `{e_{n-1}, …, e0}`).

  Differences from Bluespec:
  * The schedule is written by the designer (`≫` sequence, `∥` parallel);
    there is no scheduler. Methods are value outputs, written each cycle by
    the rule `interfaces`, which runs first unless the schedule places it.
    The two sides of `∥` must write disjoint state. A wire read before the
    rule that writes it (a later rule of the `≫` chain, or the other side of
    a `∥`) reads its default; the front end warns, naming the rule, the wire
    and the writer (`set_option xblue.wireOrder.error true` makes it an error).
  * Ports are flat (`input`, `method`) so names match the original SV. A
    struct- or vector-typed port becomes one port per leaf field, named by
    its path (`a_bits_opcode`, `io_out_3`) and listed from bit 0 up; struct
    fields pack as in Bluespec, first field highest. `only {path, …}` keeps just the named leaves (a nested
    field keeps all of its own) and `except {path, …}` on a
    port leaves those leaves out (an input leaf then reads as 0).
  * Literals: `6'd0`, `27'h7ff`, `3'b101` are sized; a bare `0` takes its
    width from context. Comments are `--` (Lean's), not `//`.
  * `if` inside a rule writes `c ? v : old` to each register it touches.
  * `r.f.g <= v` writes one field of a struct register or wire, and `v[i] <= x`
    one vector element (or one bit). A dynamic `v[i]` writes every element
    (each unchanged unless chosen), so other writes to `v` go in a later rule.
  * `r[hi:lo] <= v` writes a bit range; ranges of one register are put back
    together, highest first, with untouched bits kept.
  * `{a, b, c}` nests to the left: `{{a, b}, c}`.
  * `>>` is a logical right shift; `>`, `<=`, `>=` compare unsigned (in an
    expression, `<=` is a comparison; as a statement `x <= e;` it is a write);
    `{n{a, b}}` replicates. `x[i +: w]` (SystemVerilog) is a part-select; `x inside {a, b}` is set
    membership. An `Integer` index is static; a `Bit` index is dynamic.
  * `unique case c1 : v1; …; default : d; endcase` ORs the arms that hold
    (one-hot), giving `d` when none does; `priority case` takes the first.
  * `method T p = e with { f = v };` overrides one field of a struct output;
    `e with { f = v, g.h = u }` does the same for any struct value in an
    expression (nested fields too). `s.a.b` reads a field of a field, also
    of a local or function parameter.
  * `^x`, `&x`, `|x` (and `reduceXor/reduceAnd/reduceOr(x)`) reduce the bits
    of `x` to one.
  * A shift amount may have any width (`4'hF << pc[2:1]`): a narrower one is
    zero-extended, a wider one shifts `x` zero-extended to its width.
  * Bit patterns: `x matches 7'b0?00011` and `x inside {8'h?f, …}` compare
    only the bits that are not `?`. A pattern is not a value.
  * Compile-time `Integer`s also take `%`, `fromInteger(i)`, `valueOf(n)`, and
    their comparisons (with `!`, `&&`, `||`) are Bool constants.
  * `input Clock c;` names the clock port (it also reads as a 1-bit input).
  * Identifiers that are not declared in the module are Lean terms, so a call
    `f(x)` may name any Lean function on `RExpr`.

  Submodules. A module without a `schedule`, or with parameters, is a library
  module: it is recorded, not elaborated, and other modules (in this or later
  files) instantiate it with `Type inst <- mkName;`. Its state is flattened
  into the parent, named `inst_x` as Bluespec names it in Verilog. Its value
  methods (`method T v = e;`, `method T f(args) = e;`) are read as `inst.v`
  and `inst.f(args)`; its `method Action m(args); … endmethod` is called from
  a parent rule as `inst.m(args);` and inlined there. A submodule's rules are
  named `inst.rule`. The top schedule orders every rule of the hierarchy: it
  may name them one by one, interleaving modules (`a.r1 ≫ b.r2 ≫ a.r3`), or
  place an instance's own `schedule` as one step (`a.schedule`; an
  `interfaces` step in it is skipped, since the child's outputs are values).
  Each rule must appear exactly once. A submodule's `input x` is bound by the
  parent, `inst.x = e;`, and reads as that expression: a connection, with no
  wire and nothing to schedule.

  Parameters. `module mkQueue#(Integer entries, type t);` takes compile-time
  `Integer` (or `numeric type n`) parameters, given as call arguments, and
  `type` parameters, given by the instance's type: `Queue#(TileA) q <-
  mkQueue(2);` binds `t` to `TileA` and `entries` to 2. Inside, `t` is a type
  like any other (ports, `Reg#(t)`, `RegFile#(…, t)`, `Vector#(n, t)`,
  literals `t { … }`, field access).

  Specializations. `xblue module M = Queue#(TileA) mkQueue(2) except {p, …};`
  elaborates the generic module as the design `M`, its parameters bound and
  the listed ports removed: a removed input reads as 0, a removed output is
  not an output. This matches firtool's per-instance modules.

  `xblue typedef struct {…} T;` declares a struct type for every later
  module; `T { f: e, … }` builds one, with omitted fields zero.

  Decoupled. `interface Decoupled#(T) p;` (producer: outputs `p_valid`,
  `p_bits_*`, input `p_ready`) and `interface Flipped#(Decoupled#(T)) p;`
  (consumer) declare flat valid/ready ports; `p.valid = e;` drives an
  outward field, `p.fire` is `p.ready && p.valid`, and `mkConnection(src,
  dst);` wires a producer to a consumer (own ports or a child's `inst.p`).
  They are rewritten to the flat declarations first (XBlue/BSV/Decoupled.lean).
-/
import XBlue.Core.Common
import XBlue.BSV.Lex
import XBlue.BSV.Decoupled
namespace XBlue.BSV

open Lean Elab Command

/-- The one-hot select behind `unique case`. -/
def oneHot {S : Sig} {w : Nat} (xs : List (RExpr S 1 × RExpr S w)) (old : RExpr S w) : RExpr S w :=
  let active := xs.foldr (fun choice rest => .binop .or choice.1 rest) (.const 0)
  .binop .or (xs.foldr (fun choice rest => .binop .or
    (.mux choice.1 choice.2 (.const 0)) rest) (.const 0)) (.mux (.notOp active) old (.const 0))

/-- Bit `i` of `x`, as a 1-bit expression. -/
def bitAt {S : Sig} {w : Nat} (x : RExpr S w) (i : Nat) : RExpr S 1 :=
  .zext (.slice x i i) 1 (by simp [XBlue.sliceWidth])

/-- XOR of bits `lo .. lo + n - 1` of `x`, a balanced tree. -/
def xorRange {S : Sig} {w : Nat} (x : RExpr S w) : Nat → Nat → RExpr S 1
  | _, 0 => .const 0
  | lo, 1 => bitAt x lo
  | lo, n + 2 =>
    let h := (n + 2) / 2
    .binop .xor (xorRange x lo h) (xorRange x (lo + h) (n + 2 - h))
termination_by _ n => n
decreasing_by all_goals omega

/-- Reduction XOR (`^x`, `reduceXor(x)`): the parity of the bits of `x`. -/
def reduceXor {S : Sig} {w : Nat} (x : RExpr S w) : RExpr S 1 := xorRange x 0 w

/-- Reduction OR (`|x`, `reduceOr(x)`): some bit of `x` is set. -/
def reduceOr {S : Sig} {w : Nat} (x : RExpr S w) : RExpr S 1 := .cmp .ne x (.const 0)

/-- Reduction AND (`&x`, `reduceAnd(x)`): every bit of `x` is set. -/
def reduceAnd {S : Sig} {w : Nat} (x : RExpr S w) : RExpr S 1 := .cmp .eq (.notOp x) (.const 0)

section Shift
open Lean Elab Term Meta

/-- The width of an expression type `Expr V w`, when it is a known number. -/
def widthOf? (ty : Lean.Expr) : MetaM (Option Nat) := do
  let ty ← whnf (← instantiateMVars ty)
  unless ty.isAppOfArity ``XBlue.Expr 2 do return none
  let w ← whnf (← instantiateMVars ty.appArg!)
  if w.hasMVar then return none
  if let some n := w.rawNatLit? then return some n
  (evalNat w).run

/-- `xblue_shift% op a b` is the shift `a op b` (`op` is `shl` or `shr`) with
    a shift amount of any width, as Bluespec's `<<` and `>>` take: a narrower
    amount is zero-extended, a wider one shifts `a` zero-extended to its
    width and keeps the low bits. When the widths agree, or either is not
    known, it is the plain `binop op a b`, as before. -/
syntax (name := shiftStx) "xblue_shift% " term:max term:max term:max : term

@[term_elab shiftStx] def elabShift : TermElab := fun stx expected? => do
  tryPostponeIfNoneOrMVar expected?
  let op : Term := ⟨stx[1]⟩
  let a ← elabTerm stx[2] expected?
  let b ← elabTerm stx[3] none
  let wa ← widthOf? (← inferType a)
  let wb ← widthOf? (← inferType b)
  let aS ← exprToSyntax a
  let bS ← exprToSyntax b
  let out ← match wa, wb with
    | some x, some y =>
      if y < x then
        `(XBlue.Expr.binop $op $aS (XBlue.Expr.zext $bS $(quote x) (by decide)))
      else if x < y && 0 < x then
        `(XBlue.Expr.slice (XBlue.Expr.binop $op (XBlue.Expr.zext $aS $(quote y) (by decide)) $bS)
            $(quote (x - 1)) 0)
      else `(XBlue.Expr.binop $op $aS $bS)
    | _, _ => `(XBlue.Expr.binop $op $aS $bS)
  elabTermEnsuringType out expected?

end Shift

declare_syntax_cat bsv_type (behavior := both)
syntax (name := tNum) num : bsv_type
syntax (name := tName) ident ("#(" bsv_type,* ")")? : bsv_type
declare_syntax_cat bsv_tparam (behavior := both)
syntax (name := tpNum) &"numeric" &"type" ident : bsv_tparam

declare_syntax_cat bsv_expr (behavior := both)
declare_syntax_cat bsv_arm (behavior := both)
syntax (name := eNum) num : bsv_expr
syntax (name := eSized) sizedLit : bsv_expr
syntax (name := eId) ident : bsv_expr
syntax (name := eCall) ident noWs "(" bsv_expr,* ")" : bsv_expr
syntax (name := eParen) "(" bsv_expr ")" : bsv_expr
syntax (name := eAsc) "(" bsv_expr " : " bsv_type ")" : bsv_expr
syntax (name := eCat) "{" bsv_expr,+ "}" : bsv_expr
declare_syntax_cat bsv_sfield (behavior := both)
syntax (name := sfieldS) ident ": " bsv_expr : bsv_sfield
syntax (name := eStruct) ident " {" bsv_sfield,* "}" : bsv_expr
syntax (name := eSlice) bsv_expr noWs "[" bsv_expr " : " bsv_expr "]" : bsv_expr
syntax (name := eIndex) bsv_expr noWs "[" bsv_expr "]" : bsv_expr
syntax (name := ePart) bsv_expr noWs "[" bsv_expr " +: " bsv_expr "]" : bsv_expr
syntax (name := armS) bsv_expr " : " bsv_expr ";" : bsv_arm
syntax (name := eUnique) &"unique" &"case" bsv_arm* "endcase" : bsv_expr
syntax (name := ePriority) &"priority" &"case" bsv_arm* "endcase" : bsv_expr
syntax:75 (name := eNot) "!" bsv_expr:75 : bsv_expr
syntax:75 (name := eInv) tilde bsv_expr:75 : bsv_expr
syntax:75 (name := eRedXor) "^" bsv_expr:75 : bsv_expr
syntax:75 (name := eRedAnd) "&" bsv_expr:75 : bsv_expr
syntax:75 (name := eRedOr) "|" bsv_expr:75 : bsv_expr
syntax:72 (name := ePow) bsv_expr:73 " ** " bsv_expr:72 : bsv_expr
syntax:70 (name := eMul) bsv_expr:70 " * " bsv_expr:71 : bsv_expr
syntax:70 (name := eDiv) bsv_expr:70 " / " bsv_expr:71 : bsv_expr
syntax:70 (name := eMod) bsv_expr:70 " % " bsv_expr:71 : bsv_expr
syntax:max (name := eDot) bsv_expr noWs "." noWs ident : bsv_expr
syntax:65 (name := eAdd) bsv_expr:65 " + " bsv_expr:66 : bsv_expr
syntax:65 (name := eSub) bsv_expr:65 " - " bsv_expr:66 : bsv_expr
syntax:60 (name := eShl) bsv_expr:60 " << " bsv_expr:61 : bsv_expr
syntax:60 (name := eShr) bsv_expr:60 " >> " bsv_expr:61 : bsv_expr
syntax:55 (name := eLt) bsv_expr:56 " < " bsv_expr:56 : bsv_expr
syntax:55 (name := eGt) bsv_expr:56 " > " bsv_expr:56 : bsv_expr
syntax:55 (name := eLe) bsv_expr:56 " <= " bsv_expr:56 : bsv_expr
syntax:55 (name := eGe) bsv_expr:56 " >= " bsv_expr:56 : bsv_expr
syntax (name := eRep) "{" bsv_expr "{" bsv_expr,+ "}" "}" : bsv_expr
syntax:52 (name := eInside) bsv_expr:53 " inside " "{" bsv_expr,+ "}" : bsv_expr
syntax:52 (name := eMatches) bsv_expr:53 " matches " bsv_expr:53 : bsv_expr
syntax:50 (name := eEq) bsv_expr:51 " == " bsv_expr:51 : bsv_expr
syntax:50 (name := eNe) bsv_expr:51 " != " bsv_expr:51 : bsv_expr
syntax:45 (name := eAnd) bsv_expr:45 " & " bsv_expr:46 : bsv_expr
syntax:42 (name := eXor) bsv_expr:42 " ^ " bsv_expr:43 : bsv_expr
syntax:40 (name := eOr) bsv_expr:40 " | " bsv_expr:41 : bsv_expr
syntax:35 (name := eLAnd) bsv_expr:35 " && " bsv_expr:36 : bsv_expr
syntax:30 (name := eLOr) bsv_expr:30 " || " bsv_expr:31 : bsv_expr
syntax:20 (name := eIte) bsv_expr:21 " ? " bsv_expr:20 " : " bsv_expr:20 : bsv_expr
declare_syntax_cat bsv_field (behavior := both)
syntax (name := fieldS) ident " = " bsv_expr : bsv_field
syntax:15 (name := eWith) bsv_expr:16 " with " "{" bsv_field,* "}" : bsv_expr

declare_syntax_cat bsv_stmt (behavior := both)
syntax (name := sWrite) ident " <= " bsv_expr ";" : bsv_stmt
syntax (name := sSliceWrite) ident noWs "[" bsv_expr " : " bsv_expr "]" " <= " bsv_expr ";" : bsv_stmt
syntax (name := sIdxWrite) ident noWs "[" bsv_expr "]" " <= " bsv_expr ";" : bsv_stmt
syntax (name := sCall) ident noWs "(" bsv_expr,* ")" ";" : bsv_stmt
syntax (name := sLet) "let " ident " = " bsv_expr ";" : bsv_stmt
syntax (name := sIf) "if " "(" bsv_expr ")" bsv_stmt (" else " bsv_stmt)? : bsv_stmt
syntax (name := sBlock) &"begin" bsv_stmt* "end" : bsv_stmt
syntax (name := sFor) "for " "(" &"Integer" ident " = " bsv_expr ";" ident " < " bsv_expr ";"
  ident " = " ident " + " bsv_expr ")" bsv_stmt : bsv_stmt

declare_syntax_cat bsv_param (behavior := both)
syntax (name := pTyped) bsv_type ident : bsv_param
syntax (name := pNum) &"numeric" &"type" ident : bsv_param
declare_syntax_cat bsv_member (behavior := both)
syntax (name := memberS) bsv_type ident ";" : bsv_member

declare_syntax_cat bsv_sched (behavior := both)
syntax (name := schRule) ident : bsv_sched
syntax (name := schParen) "(" bsv_sched ")" : bsv_sched
syntax:60 (name := schSeq) bsv_sched:60 " ≫ " bsv_sched:61 : bsv_sched
syntax:65 (name := schPar) bsv_sched:65 " ∥ " bsv_sched:66 : bsv_sched

declare_syntax_cat bsv_decl (behavior := both)
syntax (name := dTypedef) &"typedef" &"struct" "{" bsv_member* "}" ident ";" : bsv_decl
syntax (name := dInput) &"input" bsv_type ident (&"except" "{" ident,* "}")?
  (&"only" "{" ident,* "}")? ";" : bsv_decl
syntax (name := dReg) &"Reg" "#(" bsv_type ")" ident " <- " &"mkReg" "(" num ")" ";" : bsv_decl
syntax (name := dRegU) &"Reg" "#(" bsv_type ")" ident " <- " &"mkRegU" ";" : bsv_decl
syntax (name := dWire) &"Wire" "#(" bsv_type ")" ident " <- " &"mkDWire" "(" num ")" ";" : bsv_decl
syntax (name := dRegFile) &"RegFile" "#(" bsv_type ", " bsv_type ")" ident " <- "
  &"mkRegFileFull" ";" : bsv_decl
syntax (name := dMethod) &"method" bsv_type ident " = " bsv_expr
  (" with " "{" bsv_field,* "}")? (&"except" "{" ident,* "}")? (&"only" "{" ident,* "}")? ";" : bsv_decl
syntax (name := dVal) bsv_type ident " = " bsv_expr ";" : bsv_decl
syntax (name := dBind) ident " = " bsv_expr ";" : bsv_decl
syntax (name := dFun) &"function" bsv_type ident "(" bsv_param,* ")" " = " bsv_expr ";" : bsv_decl
syntax (name := dRule) &"rule" ident ("(" bsv_expr ")")? ";" bsv_stmt* "endrule" : bsv_decl
syntax (name := dSched) &"schedule" bsv_sched ";" : bsv_decl
syntax (name := dInst) bsv_type ident " <- " ident ("(" bsv_expr,* ")")? ";" : bsv_decl
syntax (name := dMethodFn) &"method" bsv_type ident "(" bsv_param,* ")" " = " bsv_expr ";" : bsv_decl
syntax (name := dAction) &"method" &"Action" ident "(" bsv_param,* ")" ";" bsv_stmt* "endmethod" : bsv_decl
-- Decoupled interfaces (`XBlue/BSV/Decoupled.lean`), rewritten before elaboration
syntax (name := dIface) &"interface" bsv_type ident (&"except" "{" ident,* "}")?
  (&"only" "{" ident,* "}")? ";" : bsv_decl
syntax (name := dConnect) &"mkConnection" "(" ident ", " ident ")" ";" : bsv_decl

syntax (name := bsvModule) ("xblue " <|> "bsv ") &"module" ident ("#(" bsv_param,* ")")? ";" bsv_decl* "endmodule" : command
syntax (name := bsvTypedef) ("xblue " <|> "bsv ") &"typedef" &"struct" "{" bsv_member* "}" ident
  ("#(" bsv_tparam,* ")")? ";" : command
syntax (name := bsvAlias) ("xblue " <|> "bsv ") &"typedef" bsv_type ident ";" : command
syntax (name := bsvSpecialize) ("xblue " <|> "bsv ") &"module" ident " = " bsv_type ident
  ("(" bsv_expr,* ")")? (&"except" "{" ident,* "}")? ";" : command

/-- Modules and struct types declared so far, for use by later modules and files. -/
inductive Entry where
  /-- `params` are the `Integer`/numeric parameters, `typeParams` the `type` ones. -/
  | module (params : Array Name) (decls : Array Syntax) (typeParams : Array Name := #[])
  /-- Fields, most significant first, and the struct type of each nested field. -/
  | struct (fields : Array (Name × Nat)) (tys : Array (Name × Name) := #[])
  /-- A struct with numeric parameters, instantiated at each use. -/
  | template (params : Array Name) (members : Array Syntax)
  deriving Inhabited

initialize bsvExt : SimplePersistentEnvExtension (Name × Entry) (NameMap Entry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (n, e) => m.insert n e
    addImportedFn := fun as => as.foldl (fun m es => es.foldl (fun m (n, e) => m.insert n e) m) {}
  }

/-- A named state element or port. `ty` names its struct type, if any. -/
structure Port where
  name : Name
  width : Nat
  init : Nat := 0
  ty : Option Name := none

inductive Kind where
  | reg | wire | inp
  deriving BEq

/-- A value or function: parameters, body, and the struct type it returns. -/
structure Val where
  params : Array Name
  body : Syntax
  ty : Option Name
  /-- Struct types of the parameters. -/
  paramTys : Array (Option Name) := #[]
  /-- Widths of the `Bit`-typed parameters; `none` for `Integer`. -/
  paramWidths : Array (Option Nat) := #[]
  /-- The submodule instance whose names the body uses. -/
  scope : Name := .anonymous
  /-- Elaborate once, as a constant of the width the body has (the whole
      value of a struct output, which each of its ports slices). -/
  share : Bool := false

/-- A rule; `scope` is the submodule instance it belongs to. -/
structure RuleD where
  name : Name
  guard : Option Syntax
  body : Array Syntax
  scope : Name

/-- An `Action` method of a submodule, inlined where it is called. -/
structure ActionMethod where
  params : Array (Name × Option Name)
  body : Array Syntax
  scope : Name

structure Module where
  name : Name
  structs : Std.HashMap Name (Array (Name × Nat)) := {}
  regs : Array Port := #[]
  wires : Array Port := #[]
  /-- Output wires with the expression that drives them. -/
  outs : Array (Port × Syntax) := #[]
  /-- Field overrides of struct outputs, by output wire. -/
  outTerms : Std.HashMap Name (Unit → CommandElabM Term) := {}
  inps : Array Port := #[]
  /-- Struct-typed input bundles: name (dotted for nested fields) ↦ struct and
      the prefix of its port names. -/
  bundles : Std.HashMap Name (Name × Name) := {}
  /-- The struct type of each nested field, as `struct ++ field`. -/
  fieldTys : Std.HashMap Name Name := {}
  /-- Structs with numeric parameters. -/
  templates : Std.HashMap Name (Array Name × Array Syntax) := {}
  /-- `type` parameters of instances, as `inst ++ name`: width and struct. -/
  types : Std.HashMap Name (Nat × Option Name) := {}
  arrs : Array (Name × Nat × Nat) := #[]
  /-- Struct type of a `RegFile`'s elements, if any. -/
  arrTys : Std.HashMap Name Name := {}
  /-- Inputs that have no port (`except`), with their widths; they read as zero. -/
  absent : Std.HashMap Name Nat := {}
  /-- The clock port, from `input Clock name;` (default `clock`). -/
  clock : Option Name := none
  /-- Registers, wires and arrays each rule writes, for checking `∥`. -/
  ruleWrites : Std.HashMap Name (Array Name) := {}
  /-- Elaborate each sized value once, as `<module>.values.<name>`, and refer
      to that constant at every use (set once the signature exists). -/
  shareValues : Bool := false
  vals : Std.HashMap Name Val := {}
  rules : Array RuleD := #[]
  sched : Option Syntax := none
  /-- Schedules of submodule instances, placed whole as `inst.schedule`. -/
  subScheds : Std.HashMap Name Syntax := {}
  actions : Std.HashMap Name ActionMethod := {}
  /-- Submodule instances, as dotted paths. -/
  insts : Array Name := #[]
  /-- `Integer` parameters of instances, as `inst ++ name`. -/
  ints : Std.HashMap Name Int := {}
  /-- Inputs of submodules, as `inst.x`, with their width and struct type.
      The parent binds each with `inst.x = e;`. -/
  childInps : Array (Name × Nat × Option Name) := #[]
  /-- The instance whose body is being translated; its names resolve first. -/
  scope : Name := .anonymous
  /-- `port?` as a table, once the ports are final (`elabDesign`); empty
      while declarations are being added. -/
  portIdx : Std.HashMap Name (Kind × Port) := {}

/-- A local: a compile-time `Integer` or an expression term. -/
inductive LVal where
  | int (n : Int)
  | term (t : Term) (ty : Option Name)

abbrev Locals := Std.HashMap Name LVal

/-- A submodule's state is flattened into the parent as `inst_name`. -/
def stateName (scope n : Name) : Name :=
  if scope.isAnonymous then n
  else .mkSimple ("_".intercalate (scope.components.map toString) ++ "_" ++ n.toString)

namespace Module

def allWires (m : Module) : Array Port := m.wires ++ m.outs.map (·.1)

def port? (m : Module) (n : Name) : Option (Kind × Port) :=
  if !m.portIdx.isEmpty then m.portIdx[n]? else
  match m.regs.find? (·.name == n) with
  | some p => some (.reg, p)
  | none => match m.allWires.find? (·.name == n) with
    | some p => some (.wire, p)
    | none => (m.inps.find? (·.name == n)).map (.inp, ·)

/-- The table behind `port?`: the first register, wire or input of a name. -/
def portTable (m : Module) : Std.HashMap Name (Kind × Port) :=
  let t := m.regs.foldl (fun t p => t.insertIfNew p.name (.reg, p)) {}
  let t := m.allWires.foldl (fun t p => t.insertIfNew p.name (.wire, p)) t
  m.inps.foldl (fun t p => t.insertIfNew p.name (.inp, p)) t

def arr? (m : Module) (n : Name) : Option Nat :=
  m.arrs.findIdx? (·.1 == n)

def ident (m : Module) (n : Name) : Ident := mkIdent (m.name ++ n)
def sig (m : Module) : Ident := m.ident `signature

def declared (m : Module) (n : Name) : Bool :=
  (m.port? n).isSome || m.vals.contains n || m.rules.any (·.name == n) ||
    (m.arr? n).isSome || m.bundles.contains n || m.structs.contains n ||
    m.actions.contains n || m.insts.contains n

/-- Inside a submodule, its own names mean its renamed state and methods. -/
def resolve (m : Module) (n : Name) : Name := Id.run do
  if m.scope.isAnonymous then return n
  let comps := n.components
  let some head := comps.head? | return n
  let attach (h : Name) : Name := comps.tail.foldl (fun acc c => acc ++ c) h
  let st := stateName m.scope head
  if (m.port? st).isSome || (m.arr? st).isSome then return attach st
  let sc := m.scope ++ head
  if m.vals.contains sc || m.actions.contains sc || m.insts.contains sc then return attach sc
  return n

/-- The `Integer` parameters in scope, as locals. -/
def locals (m : Module) : Locals := m.ints.fold (init := {}) fun acc k v =>
  match k with
  | .str p f => if p == m.scope then acc.insert (.mkSimple f) (.int v) else acc
  | _ => acc

/-- The register or wire a rule writes. -/
def target (m : Module) (n : Name) : Name := m.resolve n

/-- Bit range of a struct field; the first field is the most significant. -/
def field? (m : Module) (s f : Name) : Option (Nat × Nat) := do
  let fs ← m.structs[s]?
  let i ← fs.findIdx? (·.1 == f)
  let lo := (fs.extract (i+1) fs.size).foldl (· + ·.2) 0
  return (lo + fs[i]!.2 - 1, lo)

/-- Bit range of a nested field `f.g.…` of a struct. -/
def fieldPath? (m : Module) (s : Name) : List Name → Option (Nat × Nat)
  | [] => none
  | [f] => m.field? s f
  | f :: rest => do
    let (_, lo) ← m.field? s f
    let s2 ← m.fieldTys[s ++ f]?
    let (h2, l2) ← m.fieldPath? s2 rest
    return (lo + h2, lo + l2)

end Module

def natLit (s : Syntax) : CommandElabM Nat :=
  match s.isNatLit? with
  | some n => pure n
  | none => throwErrorAt s "expected a number"

/-- A name as written, without `«»` escapes (vector elements are named `0`, `1`, …). -/
def nm (n : Name) : String := n.toString (escape := false)

def tyArgs (t : Syntax) : Array Syntax := if t[1].getNumArgs > 0 then t[1][1].getSepArgs else #[]

/-- `Bit#(w)` as syntax, for ascriptions the front end builds itself. -/
def bitType (w : Nat) : Syntax :=
  Syntax.node .none ``tName #[mkIdent `Bit, Syntax.node .none nullKind #[mkAtom "#(",
    Syntax.node .none nullKind #[Syntax.node .none ``tNum #[Syntax.mkNumLit (toString w)]], mkAtom ")"]]

/-- Ceiling log2, as Bluespec's `TLog`. -/
def clog2 (n : Nat) : Nat := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

/-- The value of a numeric type: a number, a numeric or `Integer` parameter,
    or `TAdd#`/`TSub#`/`TMul#`/`TDiv#`/`TMax#`/`TMin#`/`TLog#`/`TExp#`. -/
partial def numOf (m : Module) (env : Std.HashMap Name Nat) (t : Syntax) : Except String Nat := do
  if let some n := t.isNatLit? then return n
  match t.getKind with
  | ``tNum => match t[0].isNatLit? with
    | some n => pure n
    | none => throw "expected a number"
  | ``tName =>
    let id := t[0].getId
    let args := tyArgs t
    if args.isEmpty then
      if let some v := env[id]? then return v
      match m.ints[m.scope ++ id]? with
      | some k => if k ≥ 0 then return k.toNat else throw s!"{id} is negative"
      | none => throw s!"{id} is not a numeric parameter"
    let vs ← args.mapM (numOf m env)
    let two (f : Nat → Nat → Nat) : Except String Nat :=
      if h : vs.size = 2 then pure (f vs[0] vs[1]) else throw s!"{id} takes two arguments"
    let one (f : Nat → Nat) : Except String Nat :=
      if h : vs.size = 1 then pure (f vs[0]) else throw s!"{id} takes one argument"
    match id with
    | `TAdd => two (· + ·)
    | `TSub => two (· - ·)
    | `TMul => two (· * ·)
    | `TDiv => two fun a b => (a + b - 1) / b
    | `TMax => two max
    | `TMin => two min
    | `TLog => one clog2
    | `TExp => one (2 ^ ·)
    | _ => throw s!"{id} is not a numeric type function"
  | _ => throw "expected a numeric type"

/-- A struct instance a type needs: key, fields (most significant first),
    and the struct type of each nested field. -/
abbrev NewStruct := Name × Array (Name × Nat) × Array (Name × Name)

def isVectorKey (st : Name) : Bool := (nm st).startsWith "Vector#("

/-- Width and struct of a type, with any struct instances it creates. `Bit#(e)`,
    `Bool`, `Vector#(n, T)`, a struct or alias, a `type` parameter in scope, or
    a parameterized struct `S#(e, …)` (keyed `S#(v,…)`). -/
partial def resolveTy (m : Module) (env : Std.HashMap Name Nat) (t : Syntax) :
    Except String (Nat × Option Name × Array NewStruct) := do
  unless t.getKind == ``tName do throw "expected a type"
  let id := t[0].getId
  let args := tyArgs t
  if id == `Bit then
    let #[a] := args | throw "Bit takes one width"
    return (← numOf m env a, none, #[])
  if id == `Bool && args.isEmpty then return (1, none, #[])
  if id == `Vector then
    let #[n, e] := args | throw "Vector takes a length and an element type"
    let n ← numOf m env n
    let (w, ek, news) ← resolveTy m env e
    let ename := match ek with
      | some k => nm k
      | none => s!"Bit#({w})"
    let key := Name.mkSimple s!"Vector#({n},{ename})"
    let fields := (List.range n).reverse.toArray.map fun i => (Name.mkSimple (toString i), w)
    let tys := match ek with
      | some k => fields.map fun f => (f.1, k)
      | none => #[]
    return (n * w, some key, news.push (key, fields, tys))
  if args.isEmpty then
    if let some (w, k) := m.types[m.scope ++ id]? then return (w, k, #[])
    if let some fs := m.structs[id]? then return (fs.foldl (· + ·.2) 0, some id, #[])
    throw s!"unknown type {id}"
  let some (ps, members) := m.templates[id]? | throw s!"{id} is not a parameterized struct"
  unless ps.size == args.size do throw s!"{id} takes {ps.size} parameters"
  let vs ← args.mapM (numOf m env)
  let key := Name.mkSimple s!"{id}#({",".intercalate (vs.toList.map toString)})"
  if let some fs := m.structs[key]? then return (fs.foldl (· + ·.2) 0, some key, #[])
  let env' := (ps.zip vs).foldl (fun e (p, v) => e.insert p v) ({} : Std.HashMap Name Nat)
  let mut news : Array NewStruct := #[]
  let mut fields : Array (Name × Nat) := #[]
  let mut tys : Array (Name × Name) := #[]
  for mem in members do
    let (w, k, ns) ← resolveTy m env' mem[0]
    news := news ++ ns
    fields := fields.push (mem[1].getId, w)
    if let some k := k then tys := tys.push (mem[1].getId, k)
  return (fields.foldl (· + ·.2) 0, some key, news.push (key, fields, tys))

namespace Module

def register (m : Module) (news : Array NewStruct) : Module :=
  news.foldl (fun m (k, fs, tys) =>
    let fieldTys := tys.foldl (fun acc (f, t) => acc.insert (k ++ f) t) m.fieldTys
    { m with structs := m.structs.insert k fs, fieldTys }) m

/-- Leaves of a struct, bit 0 first: path (`a_b`), width, lowest bit. -/
partial def leaves (m : Module) (st : Name) : Array (Name × Nat × Nat) := Id.run do
  let mut out := #[]
  let mut lo := 0
  for (f, w) in (m.structs[st]?.getD #[]).reverse do
    match m.fieldTys[st ++ f]? with
    | some st2 =>
      for (p, w2, l2) in m.leaves st2 do
        out := out.push (Name.mkSimple (nm f ++ "_" ++ nm p), w2, lo + l2)
    | none => out := out.push (f, w, lo)
    lo := lo + w
  return out

/-- Register an input bundle and, under dotted names, its nested fields. -/
partial def addBundle (m : Module) (n st pre : Name) : Module := Id.run do
  let mut m := { m with bundles := m.bundles.insert n (st, pre) }
  for (f, _) in m.structs[st]?.getD #[] do
    if let some st2 := m.fieldTys[st ++ f]? then
      m := m.addBundle (n ++ f) st2 (pre.appendAfter ("_" ++ nm f))
  return m

/-- The struct type of an already resolved, possibly dotted name. -/
partial def nameTy (m : Module) (n : Name) : Option Name :=
  match m.vals[n]? with
  | some v => v.ty
  | none => match m.port? n with
    | some (_, p) => p.ty
    | none => match m.bundles[n]? with
      | some (st, _) => some st
      | none => match n with
        | .str base f => (m.nameTy base).bind fun st => m.fieldTys[st ++ Name.mkSimple f]?
        | _ => none

/-- The struct a type name means here: a `type` parameter or a struct. -/
def structKey? (m : Module) (id : Name) : Option Name :=
  match m.types[m.scope ++ id]? with
  | some (_, k) => k
  | none => if m.structs.contains id then some id else none

end Module

/-- Width and struct name of a type (struct instances it needs must already be known). -/
def typeOf (m : Module) (t : Syntax) : CommandElabM (Nat × Option Name) := do
  match resolveTy m {} t with
  | .ok (w, k, _) => return (w, k)
  | .error e => throwErrorAt t e

/-- Width and struct of a type, registering the struct instances it creates. -/
def typeOfR (m : Module) (t : Syntax) : CommandElabM (Module × Nat × Option Name) := do
  match resolveTy m {} t with
  | .ok (w, k, news) => return (m.register news, w, k)
  | .error e => throwErrorAt t e

def isInteger (t : Syntax) : Bool := t.getKind == ``tName && t[0].getId == `Integer

def readOf (m : Module) (n : Name) : CommandElabM Term := do
  if let some w := m.absent[n]? then
    return ← `((XBlue.Expr.const 0 : XBlue.RExpr $(m.sig) $(quote w)))
  match m.port? n with
  | some (.reg, _) => `(XBlue.Expr.var (XBlue.Src.reg $(m.ident n)))
  | some (.wire, _) => `(XBlue.Expr.var (XBlue.Src.wire $(m.ident n)))
  | some (.inp, _) => `(XBlue.Expr.var (XBlue.Src.inp $(m.ident n)))
  | none => throwError "{n} is not a register, wire or input"

def constTerm (n : Int) : CommandElabM Term := do
  unless n ≥ 0 do throwError "negative constant {n}"
  `(XBlue.Expr.const (BitVec.ofNat _ $(quote n.toNat)))

/-- A comparison or Bool connective: as a compile-time `Integer` it is 1 or 0. -/
partial def boolish (s : Syntax) : Bool :=
  [``eEq, ``eNe, ``eLt, ``eGt, ``eLe, ``eGe].contains s.getKind ||
    (s.getKind == ``eNot && boolish s[1]) ||
    ([``eLAnd, ``eLOr].contains s.getKind && boolish s[0] && boolish s[2]) ||
    (s.getKind == ``eParen && boolish s[1])

/-- Evaluate a compile-time `Integer` expression. -/
partial def evalInt? (loc : Locals) (s : Syntax) : Option Int :=
  let two (f : Int → Int → Int) := do
    let a ← evalInt? loc s[0]; let b ← evalInt? loc s[2]; return f a b
  match s.getKind with
  | ``eNum => s[0].isNatLit?.map Int.ofNat
  | ``eId => match loc[s[0].getId]? with
    | some (.int n) => some n
    | _ => none
  | ``eParen => evalInt? loc s[1]
  | ``eAdd => two (· + ·)
  | ``eSub => two (· - ·)
  | ``eMul => two (· * ·)
  | ``ePow => two fun a b => a ^ b.toNat
  | ``eEq => two fun a b => if a = b then 1 else 0
  | ``eNe => two fun a b => if a ≠ b then 1 else 0
  | ``eLt => two fun a b => if a < b then 1 else 0
  | ``eGt => two fun a b => if a > b then 1 else 0
  | ``eLe => two fun a b => if a ≤ b then 1 else 0
  | ``eGe => two fun a b => if a ≥ b then 1 else 0
  | ``eDiv => two fun a b => a / b
  | ``eMod => two fun a b => a % b
  -- Bool connectives on compile-time comparisons (`i < n && i != 0`)
  | ``eNot => if boolish s then do
      let a ← evalInt? loc s[1]; return if a = 0 then 1 else 0 else none
  | ``eLAnd => if boolish s then two fun a b => if a ≠ 0 ∧ b ≠ 0 then 1 else 0 else none
  | ``eLOr => if boolish s then two fun a b => if a ≠ 0 ∨ b ≠ 0 then 1 else 0 else none
  | ``eCall =>
    let args := s[2].getSepArgs
    match s[0].getId, args.toList with
    | `log2, [a] => do let v ← evalInt? loc a; return Int.ofNat (Nat.log2 v.toNat)
    | `clog2, [a] => do let v ← evalInt? loc a; return Int.ofNat (Nat.log2 (v.toNat - 1) + (if v ≤ 1 then 0 else 1))
    | `max, [a, b] => do return max (← evalInt? loc a) (← evalInt? loc b)
    | `min, [a, b] => do return min (← evalInt? loc a) (← evalInt? loc b)
    | `fromInteger, [a] => evalInt? loc a
    | `valueOf, [a] => evalInt? loc a
    | _, _ => none
  | _ => none

def staticNat (loc : Locals) (s : Syntax) : CommandElabM Nat :=
  match evalInt? loc s with
  | some n => if n ≥ 0 then pure n.toNat else throwErrorAt s "negative index"
  | none => throwErrorAt s "expected a compile-time Integer"

/-- The value of an input bundle: its ports, most significant field first. -/
partial def bundleRead (m : Module) (n : Name) : CommandElabM Term := do
  let some (st, pre) := m.bundles[n]? | throwError "{n} is not an input bundle"
  let fs := m.structs[st]?.getD #[]
  let parts ← fs.mapM fun (f, _) => do
    if (m.fieldTys[st ++ f]?).isSome then bundleRead m (n ++ f)
    else readOf m (pre.appendAfter ("_" ++ nm f))
  let mut acc := parts.back!
  for p in (parts.pop).reverse do
    acc ← `(XBlue.Expr.concat $p $acc)
  return acc

/-- A sized literal with a `?` digit: a bit pattern. -/
def isPattern (s : Syntax) : Bool :=
  s.getKind == ``eSized && (s[0][0].getAtomVal.any (· == '?'))

/-- `x` matches the bit pattern `p`: the bits that are not `?` are equal. -/
def patMatch (x : Term) (p : Syntax) : CommandElabM Term := do
  let text := p[0][0].getAtomVal
  let some (w, care, v) := sizedPatValue text | throwErrorAt p "bad bit pattern {text}"
  unless v < 2 ^ w do throwErrorAt p "{text} does not fit in {w} bits"
  `(XBlue.Expr.cmp XBlue.CmpOp.eq (XBlue.Expr.binop XBlue.BinOp.and $x
      (XBlue.Expr.const (BitVec.ofNat $(quote w) $(quote care))))
    (XBlue.Expr.const (BitVec.ofNat $(quote w) $(quote v))))

mutual

/-- The struct type of an expression, when it has one. -/
partial def structOf (m : Module) (loc : Locals) (s : Syntax) : Option Name :=
  match s.getKind with
  | ``eId =>
    let n := s[0].getId
    match loc[n]? with
    | some (.term _ ty) => ty
    | some (.int _) => none
    | none => match n with
      -- a field of a field of a local (`s.uop.prs1` on a function parameter)
      | .str base f =>
        if (n.components.head?.map loc.contains).getD false then
          (structOf m loc (Syntax.node .none ``eId #[mkIdent base])).bind
            fun st => m.fieldTys[st ++ Name.mkSimple f]?
        else m.nameTy (m.resolve n)
      | _ => m.nameTy (m.resolve n)
  | ``eCall =>
    let f := m.resolve s[0].getId
    match f with
    | .str base "sub" => if (m.arr? base).isSome then m.arrTys[base]? else (m.vals[f]?).bind (·.ty)
    | _ => (m.vals[f]?).bind (·.ty)
  | ``eParen => structOf m loc s[1]
  | ``eStruct => m.structKey? s[0].getId
  | ``eIte => structOf m loc s[2]
  | ``eAsc => match resolveTy m {} s[3] with
    | .ok (_, k, _) => k
    | .error _ => none
  | ``eIndex => (structOf m loc s[0]).bind fun st =>
    if isVectorKey st then m.fieldTys[st ++ Name.mkSimple "0"]? else none
  | ``eDot => (structOf m loc s[0]).bind fun st =>
    s[2].getId.components.foldlM (fun st f => m.fieldTys[st ++ f]?) st
  | ``eWith => structOf m loc s[0]
  | _ => none

/-- Translate a Bluespec expression to an `RExpr` term. -/
partial def expr (m : Module) (loc : Locals) (s : Syntax) : CommandElabM Term := do
  let bin (op : Term) : CommandElabM Term := do
    `(XBlue.Expr.binop $op $(← expr m loc s[0]) $(← expr m loc s[2]))
  let cmp (op : Term) : CommandElabM Term := do
    `(XBlue.Expr.cmp $op $(← expr m loc s[0]) $(← expr m loc s[2]))
  if [``eAdd, ``eSub, ``eMul, ``ePow, ``eDiv, ``eMod, ``eCall].contains s.getKind then
    if let some v := evalInt? loc s then return ← constTerm v
  -- a comparison of compile-time Integers is a Bool constant
  if boolish s && s.getKind != ``eParen then
    if let some v := evalInt? loc s then
      return ← `(XBlue.Expr.const (BitVec.ofNat 1 $(quote v.toNat)))
  if s.getKind == ``eDiv then throwErrorAt s "`/` is only for compile-time Integers"
  if s.getKind == ``eMod then throwErrorAt s "`%` is only for compile-time Integers"
  match s.getKind with
  | ``eNum => constTerm (← natLit s[0])
  | ``eSized =>
    let text := s[0][0].getAtomVal
    if isPattern s then throwErrorAt s "the bit pattern {text} can only be matched (`matches`, `inside`)"
    let some (w, v) := sizedLitValue text | throwErrorAt s "bad sized literal {text}"
    unless v < 2 ^ w do throwErrorAt s "{text} does not fit in {w} bits"
    `(XBlue.Expr.const (BitVec.ofNat $(quote w) $(quote v)))
  | ``eId => ident m loc s s[0].getId
  | ``eCall => call m loc s
  | ``eParen => expr m loc s[1]
  | ``eAsc =>
    let (w, _) ← typeOf m s[3]
    `(($(← expr m loc s[1]) : XBlue.RExpr $(m.sig) $(quote w)))
  | ``eStruct =>
    let some st := m.structKey? s[0].getId | throwErrorAt s[0] "unknown struct {s[0].getId}"
    let some fs := m.structs[st]? | throwErrorAt s[0] "unknown struct {st}"
    let given := s[2].getSepArgs.map fun f => (f[0].getId, f[2])
    for (f, _) in given do
      unless fs.any (·.1 == f) do throwErrorAt s "{st} has no field {f}"
    let parts ← fs.mapM fun (f, w) => do
      let t ← match given.find? (·.1 == f) with
        | some (_, e) => expr m loc e
        | none => constTerm 0
      `(($t : XBlue.RExpr $(m.sig) $(quote w)))
    let mut acc := parts[0]!
    for p in parts[1:] do
      acc ← `(XBlue.Expr.concat $acc $p)
    return acc
  | ``eCat =>
    let parts ← s[1].getSepArgs.mapM (expr m loc)
    let mut acc := parts[0]!
    for p in parts[1:] do
      acc ← `(XBlue.Expr.concat $acc $p)
    return acc
  | ``eSlice =>
    let hi ← staticNat loc s[2]; let lo ← staticNat loc s[4]
    `(XBlue.Expr.slice $(← expr m loc s[0]) $(quote hi) $(quote lo))
  | ``eDot =>
    let some st := structOf m loc s[0] | throwErrorAt s[0] "not a struct"
    let f := s[2].getId
    let some (hi, lo) := m.fieldPath? st f.components | throwErrorAt s[2] "{st} has no field {f}"
    `(XBlue.Expr.slice $(← expr m loc s[0]) $(quote hi) $(quote lo))
  | ``eIndex =>
    let x ← expr m loc s[0]
    if let some st := structOf m loc s[0] then
      if isVectorKey st then
        let fs := m.structs[st]?.getD #[]
        let n := fs.size
        let w := (fs[0]?.map (·.2)).getD 0
        let elem (i : Nat) : CommandElabM Term :=
          `(XBlue.Expr.slice $x $(quote (i * w + w - 1)) $(quote (i * w)))
        match evalInt? loc s[2] with
        | some _ =>
          let i ← staticNat loc s[2]
          unless i < n do throwErrorAt s[2] "index {i} is out of range for {nm st}"
          return ← elem i
        | none =>
          -- by value: a balanced tree of 2:1 muxes on the index bits, bit 0
          -- first; indices past the end select element 0
          let idx ← expr m loc s[2]
          let mut level : Array Term ← (List.range n).toArray.mapM elem
          let mut bit := 0
          while level.size > 1 do
            let b ← `(XBlue.Expr.slice $idx $(quote bit) $(quote bit))
            let e0 ← elem 0
            let mut next : Array Term := #[]
            for j in [0:(level.size + 1) / 2] do
              let lo := level[2 * j]!
              let hi := level[2 * j + 1]?.getD e0
              next := next.push (← `(XBlue.Expr.mux $b $hi $lo))
            level := next
            bit := bit + 1
          -- out of range (only possible with a wider index): element 0
          return ← `(XBlue.Expr.mux (XBlue.Expr.cmp XBlue.CmpOp.ult (XBlue.Expr.zext $idx 64 (by decide))
              (XBlue.Expr.const (BitVec.ofNat 64 $(quote n)))) $(level[0]!) $(← elem 0))
    match evalInt? loc s[2] with
    | some i =>
      let i ← staticNat loc s[2]
      `(XBlue.Expr.slice $x $(quote i) $(quote i))
    | none => `(XBlue.Expr.dynSlice $x $(← expr m loc s[2]) 1)
  | ``ePart =>
    let w ← staticNat loc s[4]
    `(XBlue.Expr.dynSlice $(← expr m loc s[0]) $(← expr m loc s[2]) $(quote w))
  | ``eUnique | ``ePriority =>
    let arms := s[2].getArgs
    let some last := arms.back? | throwErrorAt s "a case needs a default arm"
    unless last[0].getKind == ``eId && last[0][0].getId == `default do
      throwErrorAt last "the last arm must be `default : …;`"
    let fallback ← expr m loc last[2]
    let pairs ← (arms.pop).mapM fun a => do return (← expr m loc a[0], ← expr m loc a[2])
    if s.getKind == ``ePriority then
      pairs.foldrM (fun (c, v) acc => `(XBlue.Expr.mux $c $v $acc)) fallback
    else
      let list ← pairs.mapM fun (c, v) => `(($c, $v))
      `(XBlue.BSV.oneHot [$list,*] $fallback)
  | ``eNot | ``eInv => `(XBlue.Expr.notOp $(← expr m loc s[1]))
  | ``eRedXor => `(XBlue.BSV.reduceXor $(← expr m loc s[1]))
  | ``eRedAnd => `(XBlue.BSV.reduceAnd $(← expr m loc s[1]))
  | ``eRedOr => `(XBlue.BSV.reduceOr $(← expr m loc s[1]))
  | ``eMul => bin (← `(XBlue.BinOp.mul))
  | ``eAdd => bin (← `(XBlue.BinOp.add))
  | ``eSub => bin (← `(XBlue.BinOp.sub))
  | ``eShl => `(xblue_shift% XBlue.BinOp.shl $(← expr m loc s[0]) $(← expr m loc s[2]))
  | ``eShr => `(xblue_shift% XBlue.BinOp.shr $(← expr m loc s[0]) $(← expr m loc s[2]))
  | ``eAnd | ``eLAnd => bin (← `(XBlue.BinOp.and))
  | ``eOr | ``eLOr => bin (← `(XBlue.BinOp.or))
  | ``eXor => bin (← `(XBlue.BinOp.xor))
  | ``eEq => cmp (← `(XBlue.CmpOp.eq))
  | ``eNe => cmp (← `(XBlue.CmpOp.ne))
  | ``eLt => cmp (← `(XBlue.CmpOp.ult))
  | ``eGt => cmp (← `(XBlue.CmpOp.ugt))
  | ``eLe => cmp (← `(XBlue.CmpOp.ule))
  | ``eGe => cmp (← `(XBlue.CmpOp.uge))
  | ``eRep =>
    let n ← staticNat loc s[1]
    let parts ← s[3].getSepArgs.mapM (expr m loc)
    let mut acc := parts[0]!
    for p in parts[1:] do
      acc ← `(XBlue.Expr.concat $acc $p)
    `(XBlue.Expr.repeat_ $(quote n) $acc)
  | ``eInside =>
    let x ← expr m loc s[0]
    let opts ← s[3].getSepArgs.mapM fun o => do
      if isPattern o then patMatch x o else `(XBlue.Expr.cmp XBlue.CmpOp.eq $x $(← expr m loc o))
    opts.foldrM (fun o acc => do `(XBlue.Expr.binop XBlue.BinOp.or $o $acc)) (← constTerm 0)
  | ``eMatches =>
    let x ← expr m loc s[0]
    if isPattern s[2] then patMatch x s[2]
    else `(XBlue.Expr.cmp XBlue.CmpOp.eq $x $(← expr m loc s[2]))
  | ``eWith =>
    let some st := structOf m loc s[0] | throwErrorAt s[0] "`with` needs a struct value"
    let some fs := m.structs[st]? | throwErrorAt s[0] "unknown struct {st}"
    let total := fs.foldl (· + ·.2) 0
    let base ← expr m loc s[0]
    let mut ovs : Array (Nat × Nat × Term) := #[]
    for f in s[3].getSepArgs do
      let some (hi, lo) := m.fieldPath? st f[0].getId.components
        | throwErrorAt f[0] "{nm st} has no field {f[0].getId}"
      if ovs.any fun (h, l, _) => !(hi < l || h < lo) then
        throwErrorAt f[0] "{f[0].getId} overlaps another field of this `with`"
      ovs := ovs.push (hi, lo, ← `(($(← expr m loc f[2]) : XBlue.RExpr $(m.sig) $(quote (hi - lo + 1)))))
    let sorted := ovs.qsort fun a b => a.1 > b.1
    let mut pieces : Array Term := #[]
    let mut top : Int := total - 1
    for (hi, lo, v) in sorted do
      if (hi : Int) < top then
        pieces := pieces.push (← `(XBlue.Expr.slice $base $(quote top.toNat) $(quote (hi + 1))))
      pieces := pieces.push v
      top := (lo : Int) - 1
    if top ≥ 0 then pieces := pieces.push (← `(XBlue.Expr.slice $base $(quote top.toNat) 0))
    let some last := pieces.back? | return base
    let mut acc := last
    for q in (pieces.pop).reverse do
      acc ← `(XBlue.Expr.concat $q $acc)
    `(($acc : XBlue.RExpr $(m.sig) $(quote total)))
  | ``eIte =>
    match evalInt? loc s[0] with
    | some c => expr m loc (if c ≠ 0 then s[2] else s[4])
    | none => `(XBlue.Expr.mux $(← expr m loc s[0]) $(← expr m loc s[2]) $(← expr m loc s[4]))
  | ``ePow => constTerm (← staticNat loc s)
  | _ => throwErrorAt s "unsupported expression"

/-- A name, possibly dotted: a local, value, port, input bundle or field of one. -/
partial def ident (m : Module) (loc : Locals) (s : Syntax) (n : Name) (resolved : Bool := false) :
    CommandElabM Term := do
  if let some v := loc[n]? then
    return ← match v with
      | .int k => constTerm k
      | .term t _ => pure t
  if n == `True then return ← `(XBlue.Expr.const (BitVec.ofNat 1 1))
  if n == `False then return ← `(XBlue.Expr.const (BitVec.ofNat 1 0))
  let isLocal := match n.components.head? with
    | some h => loc.contains h
    | none => false
  let n := if isLocal || resolved then n else m.resolve n
  if let some v := m.vals[n]? then
    unless v.params.isEmpty do throwErrorAt s "{n} is a function; call it with arguments"
    let mv := { m with scope := v.scope }
    -- A sized value is the same expression wherever it is read, so it is
    -- elaborated once as a constant; each use still reads the state at that use.
    if m.shareValues && v.body.getKind == ``eAsc then
      let c := m.name ++ `values ++ n
      unless (← getEnv).contains ((← getCurrNamespace) ++ c) do
        let (w, _) ← typeOf mv v.body[3]
        let body ← expr mv mv.locals v.body
        elabCommand (← `(command| def $(mkIdent c) : XBlue.RExpr $(m.sig) $(quote w) := $body))
      return mkIdent c
    if m.shareValues && v.share then
      let c := m.name ++ `values ++ n
      unless (← getEnv).contains ((← getCurrNamespace) ++ c) do
        let body ← expr mv mv.locals v.body
        elabCommand (← `(command| def $(mkIdent c) := ($body : XBlue.RExpr $(m.sig) _)))
      return mkIdent c
    return ← expr mv mv.locals v.body
  if (m.port? n).isSome || m.absent.contains n then return ← readOf m n
  if m.bundles.contains n then return ← bundleRead m n
  -- a field of a struct-typed name
  match n with
  | .str base f =>
    if let some (st, pre) := m.bundles[base]? then
      if (m.field? st (.mkSimple f)).isSome then
        if m.bundles.contains n then return ← bundleRead m n
        return ← readOf m (pre.appendAfter ("_" ++ f))
    -- `n` is already resolved; look its base up without resolving again
    let baseTy : Option Name :=
      if isLocal then structOf m loc (Syntax.node .none ``eId #[mkIdent base])
      else m.nameTy base
    if let some st := baseTy then
      if let some (hi, lo) := m.field? st (.mkSimple f) then
        let b ← ident m loc s base (resolved := !isLocal)
        return ← `(XBlue.Expr.slice $b $(quote hi) $(quote lo))
      throwErrorAt s "{st} has no field {f}"
    if base != .anonymous && m.declared base then
      throwErrorAt s "{base} has no field {f}"
    return mkIdent n
  | _ => return mkIdent n

/-- A call: `zeroExtend`, an array read `a.sub(i)`, a module function, or Lean. -/
partial def call (m : Module) (loc : Locals) (s : Syntax) : CommandElabM Term := do
  let f := s[0].getId
  let argStx := s[2].getSepArgs
  if f == `zeroExtend || f == `signExtend then
    unless argStx.size == 1 do throwErrorAt s "{f} takes one argument"
    let a ← expr m loc argStx[0]!
    return ← if f == `zeroExtend then `(XBlue.Expr.zext $a _ (by decide))
      else `(XBlue.Expr.sext $a _ (by decide))
  let builtin := !(m.vals.contains (m.resolve f))
  if builtin && [`reduceXor, `reduceAnd, `reduceOr].contains f then
    unless argStx.size == 1 do throwErrorAt s "{f} takes one argument"
    return ← `($(mkIdent (`XBlue.BSV ++ f)) $(← expr m loc argStx[0]!))
  if builtin && (f == `fromInteger || f == `valueOf) then
    throwErrorAt s "{f} needs a compile-time Integer"
  if f == `vec && !(m.vals.contains (m.resolve f)) then
    -- `vec(e0, e1, …)`: element 0 first, so at bit 0
    let parts ← argStx.reverse.mapM (expr m loc)
    let some first := parts[0]? | throwErrorAt s "vec needs elements"
    let mut acc := first
    for p in parts[1:] do
      acc ← `(XBlue.Expr.concat $acc $p)
    return acc
  let f := m.resolve f
  if let .str base "sub" := f then
    if (m.arr? base).isSome then
      unless argStx.size == 1 do throwErrorAt s "sub takes one index"
      return ← `(XBlue.RExpr.readArray $(m.ident base) $(← expr m loc argStx[0]!))
  if let some v := m.vals[f]? then
    unless v.params.size == argStx.size do throwErrorAt s "{f} expects {v.params.size} arguments"
    let mut inner : Locals := ({ m with scope := v.scope } : Module).locals
    -- the compile-time `Integer` arguments, while every argument is one
    let mut ints : Option (Array Int) := some #[]
    for h : i in [0:argStx.size] do
      let a := argStx[i]
      let val ← match (v.paramWidths[i]?).join, evalInt? loc a with
        | none, some k => pure (LVal.int k)
        | some w, _ => do
          pure (LVal.term (← `(($(← expr m loc a) : XBlue.RExpr $(m.sig) $(quote w))))
            ((v.paramTys[i]?).join <|> structOf m loc a))
        | none, none => do
          pure (LVal.term (← expr m loc a) ((v.paramTys[i]?).join <|> structOf m loc a))
      ints := match ints, val with
        | some ks, .int k => some (ks.push k)
        | _, _ => none
      inner := inner.insert v.params[i]! val
    -- A sized function of compile-time `Integer`s alone is the same expression
    -- at every call with the same arguments: elaborated once, as a constant.
    if let some ks := ints then
      if m.shareValues && v.body.getKind == ``eAsc then
        let c := m.name ++ `values ++ f ++ .mkSimple ("call#" ++ ",".intercalate (ks.toList.map toString))
        unless (← getEnv).contains ((← getCurrNamespace) ++ c) do
          let body ← expr { m with scope := v.scope } inner v.body
          elabCommand (← `(command| def $(mkIdent c) := ($body : XBlue.RExpr $(m.sig) _)))
        return mkIdent c
    return ← expr { m with scope := v.scope } inner v.body
  let args ← argStx.mapM (expr m loc)
  `($(mkIdent f) $args*)

end

/-- One write of a rule body: a whole register or wire, or a bit range of one. -/
structure Wr where
  name : Name
  range : Option (Nat × Nat)
  val : Term
  deriving Inhabited

/-- One array write: array, enable (none = always), index, data. -/
structure AWr where
  name : Name
  en : Option Term
  idx : Term
  data : Term

def oldValue (m : Module) (n : Name) : Option (Nat × Nat) → CommandElabM Term
  | none => readOf m n
  | some (hi, lo) => do `(XBlue.Expr.slice $(← readOf m n) $(quote hi) $(quote lo))

/-- Put the bit-range writes of `n` back together into one value. -/
def assemble (m : Module) (n : Name) (ws : Array Wr) : CommandElabM Term := do
  if let some w := ws.find? (·.range.isNone) then
    unless ws.size == 1 do throwError "{n} is written whole and in parts"
    return w.val
  let some (_, p) := m.port? n | throwError "{n} is not a register or wire"
  let sorted := ws.qsort fun a b => (a.range.get!.1) > (b.range.get!.1)
  let mut pieces : Array Term := #[]
  let mut top : Int := p.width - 1
  for w in sorted do
    let (hi, lo) := w.range.get!
    if (hi : Int) > top then throwError "overlapping or out-of-range writes to {n}"
    if (hi : Int) < top then pieces := pieces.push (← oldValue m n (some (top.toNat, hi + 1)))
    pieces := pieces.push w.val
    top := (lo : Int) - 1
  if top ≥ 0 then pieces := pieces.push (← oldValue m n (some (top.toNat, 0)))
  if pieces.size == 1 && sorted.size == 1 && sorted[0]!.range == some (p.width - 1, 0) then
    return pieces[0]!
  let mut acc := pieces.back!
  for q in (pieces.pop).reverse do
    acc ← `(XBlue.Expr.concat $q $acc)
  return acc

def names (ws : Array Wr) : Array Name := Id.run do
  let mut out := #[]
  for w in ws do
    unless out.contains w.name do out := out.push w.name
  return out

/-- The register a dotted write `r.f.g` targets, and the field's bit range. -/
def fieldTarget (m : Module) (stx : Syntax) (n : Name) : CommandElabM (Name × Nat × Nat) := do
  let comps := n.components
  for k in [1:comps.length] do
    let base := (comps.take (comps.length - k)).foldl (· ++ ·) .anonymous
    if let some (_, p) := m.port? base then
      let some st0 := p.ty | throwErrorAt stx "{base} is not a struct"
      let mut st := st0
      let mut lo := 0
      let mut hi := p.width - 1
      for f in comps.drop (comps.length - k) do
        let some (fh, fl) := m.field? st f | throwErrorAt stx "{st} has no field {f}"
        hi := lo + fh; lo := lo + fl
        match m.fieldTys[st ++ f]? with
        | some st2 => st := st2
        | none => pure ()
      return (base, hi, lo)
  throwErrorAt stx "{n} is not a register or wire, or a field of one"

/-- Translate a rule body to its writes, in order of first assignment. -/
partial def stmts (m : Module) (loc : Locals) (ss : Array Syntax) :
    CommandElabM (Array Wr × Array AWr) := do
  let mut loc := loc
  let mut out : Array Wr := #[]
  let mut arrs : Array AWr := #[]
  let add (out : Array Wr) (s : Syntax) (w : Wr) : CommandElabM (Array Wr) := do
    if out.any fun o => o.name == w.name && (o.range == w.range || o.range.isNone || w.range.isNone) then
      throwErrorAt s "{w.name} is written twice in one rule"
    match m.port? w.name with
    | some (.reg, _) | some (.wire, _) => pure (out.push w)
    | _ => throwErrorAt s "{w.name} is not a register or wire"
  for s in ss do
    match s.getKind with
    | ``sLet =>
      let v ← match evalInt? loc s[3] with
        | some k => pure (LVal.int k)
        | none => do pure (LVal.term (← expr m loc s[3]) (structOf m loc s[3]))
      loc := loc.insert s[1].getId v
    | ``sWrite =>
      let n := m.target s[0].getId
      if (m.port? n).isSome then
        out ← add out s ⟨n, none, ← expr m loc s[2]⟩
      else
        -- `r.f.g <= e`: a field of a struct-typed register or wire
        let (base, hi, lo) ← fieldTarget m s[0] n
        out ← add out s ⟨base, some (hi, lo), ← expr m loc s[2]⟩
    | ``sIdxWrite =>
      let n := m.target s[0].getId
      let some (_, p) := m.port? n | throwErrorAt s[0] "{n} is not a register or wire"
      -- element width and count: a vector's elements, or the bits of a Bit
      let (w, cnt) := match p.ty with
        | some st => if isVectorKey st then
            let fs := m.structs[st]?.getD #[]; ((fs[0]?.map (·.2)).getD 1, fs.size) else (1, p.width)
        | none => (1, p.width)
      let v ← expr m loc s[5]
      match evalInt? loc s[2] with
      | some _ =>
        let i ← staticNat loc s[2]
        unless i < cnt do throwErrorAt s[2] "index {i} is out of range"
        out ← add out s ⟨n, some (i * w + w - 1, i * w), v⟩
      | none =>
        -- by value: element k takes `e` when the index is k
        let idx ← expr m loc s[2]
        for k in [0:cnt] do
          let old ← oldValue m n (some (k * w + w - 1, k * w))
          out ← add out s ⟨n, some (k * w + w - 1, k * w), ← `(XBlue.Expr.mux
            (XBlue.Expr.cmp XBlue.CmpOp.eq $idx (XBlue.Expr.const (BitVec.ofNat _ $(quote k)))) $v $old)⟩
    | ``sSliceWrite =>
      let hi ← staticNat loc s[2]; let lo ← staticNat loc s[4]
      out ← add out s ⟨m.target s[0].getId, some (hi, lo), ← expr m loc s[7]⟩
    | ``sCall =>
      let f := m.resolve s[0].getId
      if let some act := m.actions[f]? then
        let args := s[2].getSepArgs
        unless act.params.size == args.size do
          throwErrorAt s "{f} expects {act.params.size} arguments"
        let mut inner : Locals := ({ m with scope := act.scope } : Module).locals
        for ((p, ty), a) in act.params.zip args do
          let val ← match evalInt? loc a with
            | some k => pure (LVal.int k)
            | none => do pure (LVal.term (← expr m loc a) (ty <|> structOf m loc a))
          inner := inner.insert p val
        let (ws, as) ← stmts { m with scope := act.scope } inner act.body
        for w in ws do out ← add out s w
        arrs := arrs ++ as
        continue
      let .str base "upd" := f | throwErrorAt s "only RegFile .upd(i, v) and Action methods can be called here"
      unless (m.arr? base).isSome do throwErrorAt s "{base} is not a RegFile"
      let args := s[2].getSepArgs
      unless args.size == 2 do throwErrorAt s "upd takes an index and a value"
      arrs := arrs.push ⟨base, none, ← expr m loc args[0]!, ← expr m loc args[1]!⟩
    | ``sBlock =>
      let (ws, as) ← stmts m loc s[1].getArgs
      for w in ws do out ← add out s w
      arrs := arrs ++ as
    | ``sFor =>
      let i := s[3].getId
      unless s[7].getId == i && s[11].getId == i && s[13].getId == i do
        throwErrorAt s "the loop must count one Integer variable"
      let start ← staticNat loc s[5]
      let stop ← staticNat loc s[9]
      let step ← staticNat loc s[15]
      unless step > 0 do throwErrorAt s "the loop step must be positive"
      let mut k := start
      while k < stop do
        let (ws, as) ← stmts m (loc.insert i (.int k)) #[s[17]]
        for w in ws do out ← add out s w
        arrs := arrs ++ as
        k := k + step
    | ``sIf =>
      match evalInt? loc s[2] with
      | some c =>
        let branch := if c ≠ 0 then some s[4] else if s[5].getNumArgs > 0 then some s[5][1] else none
        if let some b := branch then
          let (ws, as) ← stmts m loc #[b]
          for w in ws do out ← add out s w
          arrs := arrs ++ as
      | none =>
      let c ← expr m loc s[2]
      let (a, aa) ← stmts m loc #[s[4]]
      let (b, ba) ← if s[5].getNumArgs > 0 then stmts m loc #[s[5][1]] else pure (#[], #[])
      for n in names (a ++ b) do
        let wa := a.filter (·.name == n)
        let wb := b.filter (·.name == n)
        if (wa ++ wb).any (·.range.isNone) then
          let va ← if wa.isEmpty then readOf m n else assemble m n wa
          let vb ← if wb.isEmpty then readOf m n else assemble m n wb
          out ← add out s ⟨n, none, ← `(XBlue.Expr.mux $c $va $vb)⟩
        else
          let mut ranges : Array (Nat × Nat) := #[]
          for w in wa ++ wb do
            unless ranges.contains w.range.get! do ranges := ranges.push w.range.get!
          for r in ranges do
            let va ← match wa.find? (·.range == some r) with
              | some w => pure w.val
              | none => oldValue m n (some r)
            let vb ← match wb.find? (·.range == some r) with
              | some w => pure w.val
              | none => oldValue m n (some r)
            out ← add out s ⟨n, some r, ← `(XBlue.Expr.mux $c $va $vb)⟩
      for w in aa do
        arrs := arrs.push { w with en := some (← match w.en with
          | some e => `(XBlue.Expr.binop XBlue.BinOp.and $c $e)
          | none => pure c) }
      for w in ba do
        let nc ← `(XBlue.Expr.notOp $c)
        arrs := arrs.push { w with en := some (← match w.en with
          | some e => `(XBlue.Expr.binop XBlue.BinOp.and $nc $e)
          | none => pure nc) }
    | _ => throwErrorAt s "unsupported statement"
  return (out, arrs)

def writeOf (m : Module) (n : Name) (v : Term) : CommandElabM Term := do
  match m.port? n with
  | some (.reg, _) => `(XBlue.Common.putR $(m.ident n) $v)
  | _ => `(XBlue.Common.putW $(m.ident n) $v)

def arrayWriteOf (m : Module) (w : AWr) : CommandElabM Term := do
  let i := (m.arr? w.name).get!
  let (_, a, d) := m.arrs[i]!
  let shape ← `(XBlue.ArrayShape.mk $(quote a) $(quote d) $(quote (2 ^ a)) 8)
  let dst := m.ident w.name
  let idx := w.idx
  let dat := w.data
  let ty ← `(XBlue.ArrayWrite $(m.sig))
  match w.en with
  | some e => `(({ shape := $shape, dst := $dst, en := $e, idx := $idx, data := $dat, mask := none } : $ty))
  | none => `(({ shape := $shape, dst := $dst, idx := $idx, data := $dat, mask := none } : $ty))

/-- What `schedTerm` collects: the rules placed, in schedule order, and each
    `≫` or `∥` as the ranges of `used` its two sides placed, for `checkWireOrder`. -/
structure SchedSt where
  used : Array Name := #[]
  /-- `(before, mid, after, par?, syntax)`: the left side placed
      `used[before:mid]`, the right side `used[mid:after]`. -/
  splits : Array (Nat × Nat × Nat × Bool × Syntax) := #[]

/-- The flattened schedule. A name is a rule of this module, a rule of an
    instance (`inst.rule`), or a whole instance's schedule (`inst.schedule`).
    The rules placed are collected, to check that each appears exactly once. -/
partial def schedTerm (m : Module) (scope : Name) (s : Syntax) :
    StateT SchedSt CommandElabM Term := do
  match s.getKind with
  | ``schRule =>
    let n := s[0].getId
    if n == `interfaces then
      -- A submodule's outputs are values its parent reads where it uses them,
      -- so its own `interfaces` step does nothing inside the parent.
      unless scope.isAnonymous do return ← `(XBlue.Sched.skip)
      modify fun st => { st with used := st.used.push `interfaces }
      return ← `(XBlue.Sched.rule "interfaces" $(m.ident `interfaces))
    let full := scope ++ n
    if let .str inst "schedule" := full then
      if m.insts.contains inst then
        let some sub := m.subScheds[inst]? | throwErrorAt s "{inst} has no schedule"
        return ← schedTerm m inst sub
    unless m.rules.any (·.name == full) do throwErrorAt s "no rule named {full}"
    modify fun st => { st with used := st.used.push full }
    `(XBlue.Sched.rule $(quote full.toString) $(m.ident (`rules ++ full)))
  | ``schParen => schedTerm m scope s[1]
  | ``schSeq =>
    let before := (← get).used.size
    let a ← schedTerm m scope s[0]
    let mid := (← get).used.size
    let b ← schedTerm m scope s[2]
    modify fun st => { st with splits := st.splits.push (before, mid, st.used.size, false, s) }
    `(XBlue.Sched.seq $a $b)
  | ``schPar =>
    let before := (← get).used.size
    let a ← schedTerm m scope s[0]
    let mid := (← get).used.size
    let b ← schedTerm m scope s[2]
    let used := (← get).used
    let writes (rs : Array Name) := rs.foldl (fun acc r => acc ++ (m.ruleWrites[r]?.getD #[])) #[]
    let wa := writes (used.extract before mid)
    for x in writes (used.extract mid used.size) do
      if wa.contains x then
        throwErrorAt s "both sides of ∥ write {x}; rules in parallel must write disjoint state"
    modify fun st => { st with splits := st.splits.push (before, mid, used.size, true, s) }
    `(XBlue.Sched.par $a $b)
  | _ => throwErrorAt s "unsupported schedule"

/-- The wires a rule reads: the `Mem`s in `wires` that the elaborated
    constant `c` (a rule's `Action`) refers to, looking through the shared
    `<module>.values.*` constants it uses (`cache` holds theirs). A write
    also names its wire, so the caller drops the wires the rule writes. The
    reads are syntactic: a wire under a mux arm that is never taken, or in a
    field of a value the rule does not use, still counts. -/
partial def wireReads (env : Environment) (wires : Std.HashSet Name) (valuesPfx : Name)
    (cache : Std.HashMap Name (Array Name)) (c : Name) :
    Array Name × Std.HashMap Name (Array Name) := Id.run do
  if let some r := cache[c]? then return (r, cache)
  let some v := (env.find? c).bind (·.value?) | return (#[], cache)
  let mut cache := cache
  let mut out : Array Name := #[]
  for k in v.getUsedConstants do
    if wires.contains k then
      unless out.contains k do out := out.push k
    else if valuesPfx.isPrefixOf k then
      let (r, cache') := wireReads env wires valuesPfx cache k
      cache := cache'
      for x in r do
        unless out.contains x do out := out.push x
  return (out, cache.insert c out)

register_option xblue.wireOrder.error : Bool := {
  defValue := false
  descr := "make a rule reading a wire that a later rule of its `≫` chain (or the other \
    side of its `∥`) writes an error rather than a warning"
}

/-- A wire read before it is written reads its default: report each rule
    that reads a wire written by a rule after it in a `≫` chain, or by the
    other side of a `∥`. `reads` and `m.ruleWrites` are by rule; `splits`
    and `used` come from `schedTerm`. -/
def checkWireOrder (m : Module) (reads : Std.HashMap Name (Array Name))
    (used : Array Name) (splits : Array (Nat × Nat × Nat × Bool × Syntax)) :
    CommandElabM Unit := do
  let asError := xblue.wireOrder.error.get (← getOptions)
  let wireNames : Array Name := m.allWires.map (·.name)
  let mut seen : Std.HashSet (Name × Name × Name) := {}
  for (before, mid, after, par, stx) in splits do
    let left := used.extract before mid
    let right := used.extract mid after
    -- `≫`: the left side reads what the right writes; `∥`: either way
    let pairs := if par then #[(left, right), (right, left)] else #[(left, right)]
    for (readers, writers) in pairs do
      for r in readers do
        for w in reads[r]?.getD #[] do
          unless wireNames.contains w do continue
          for r' in writers do
            unless (m.ruleWrites[r']?.getD #[]).contains w do continue
            if seen.contains (r, w, r') then continue
            seen := seen.insert (r, w, r')
            let msg := m!"{m.name}: rule {r} reads wire {w}, which {r'} writes " ++
              (if par then m!"on the other side of ∥; " else m!"later in the ≫ chain; ") ++
              m!"{r} reads the wire's default, not {r'}'s value. Schedule {r'} first."
            if asError then logErrorAt stx msg else logWarningAt stx msg

partial def mentions (s : Syntax) (n : Name) : Bool :=
  (s.getKind == ``schRule && s[0].getId == n) || s.getArgs.any (mentions · n)

def namesTerm (ps : Array Name) : CommandElabM Term := do
  let nil ← `(XBlue.HList.nil)
  ps.foldrM (fun p acc => `(XBlue.HList.cons $(quote p.toString) $acc)) nil

def initTerm (ps : Array Port) : CommandElabM Term := do
  if ps.all (·.init == 0) then return ← `(XBlue.Common.zeros _)
  let nil ← `(XBlue.HList.nil)
  ps.foldrM (fun p acc =>
    `(XBlue.HList.cons (BitVec.ofNat $(quote p.width) $(quote p.init)) $acc)) nil

def widths (ps : Array Port) : CommandElabM Term := do
  let ws : Array Term := ps.map fun p => quote p.width
  `([$ws,*])

/-- An empty module that knows every struct, alias and template declared so far. -/
def withGlobals (env : Environment) (name : Name) : Module :=
  (bsvExt.getState env).toList.foldl (fun m (n, e) => match e with
    | .struct fs tys =>
      let fieldTys := tys.foldl (fun acc (f, t) => acc.insert (n ++ f) t) m.fieldTys
      { m with structs := m.structs.insert n fs, fieldTys }
    | .template ps ms => { m with templates := m.templates.insert n (ps, ms) }
    | .module .. => m) ({ name } : Module)

def structParam (m : Module) (t : Syntax) : Option Name :=
  if isInteger t then none else match resolveTy m {} t with
    | .ok (_, k, _) => k
    | .error _ => none

/-- Ascribe a value body with its declared type, unless it is an `Integer`. -/
def typedBody (m : Module) (t body : Syntax) : CommandElabM (Module × Option Name × Syntax) := do
  if isInteger t then return (m, none, body)
  let (m, w, ty) ← typeOfR m t
  return (m, ty, Syntax.node .none ``eAsc #[mkAtom "(", body, mkAtom " : ", bitType w, mkAtom ")"])

/-- Leaves a port omits: those named by `except`, or those not named (nor
    under a named nested field) by `only`. -/
def omittedLeaves (ls : Array (Name × Nat × Nat)) (exc only : Syntax) : Array Name :=
  let ex := if exc.getNumArgs > 0 then exc[2].getSepArgs.map (·.getId) else #[]
  if only.getNumArgs == 0 then ex else
    let keep := only[2].getSepArgs.map (fun i => nm i.getId)
    ex ++ (ls.filter fun (f, _, _) =>
      let n := nm f
      !keep.any fun k => n == k || n.startsWith (k ++ "_")).map (·.1)

/-- Add a module's declarations. In a submodule instance (`scope` not
    anonymous) state is renamed `inst_x`, methods become `inst.m`, and value
    methods are values rather than ports. -/
partial def addDecls (m0 : Module) (decls : Array Syntax) (scope : Name) : CommandElabM Module := do
  let mut m := { m0 with scope }
  let top := scope.isAnonymous
  for d in decls do
    -- `Reg#(T) r <- mkReg(0);` also reads as an instance; the declaration wins
    let d := if d.getKind == choiceKind then (d.getArgs.find? (·.getKind != ``dInst)).getD d[0] else d
    let fresh (n : Name) : CommandElabM Unit := do
      if m.declared n then throwErrorAt d "{n} is already declared"
    let topOnly (what : String) : CommandElabM Unit := do
      unless top do throwErrorAt d "{what} is not allowed in a submodule yet"
    match d.getKind with
    | ``dTypedef =>
      fresh d[5].getId
      let mut fs := #[]
      let mut tys := #[]
      for mem in d[3].getArgs do
        let (m', w, k) ← typeOfR m mem[0]
        m := m'
        fs := fs.push (mem[1].getId, w)
        if let some k := k then tys := tys.push (mem[1].getId, k)
      m := m.register #[(d[5].getId, fs, tys)]
    | ``dInput =>
      if d[1].getKind == ``tName && d[1][0].getId == `Clock then
        -- The rule semantics has one implicit clock; this names its port. The
        -- port also reads as a 1-bit input (it may be forwarded or bound).
        if top then
          if m.clock.isSome then throwErrorAt d "only one clock"
          fresh d[2].getId
          m := { m with clock := some d[2].getId, inps := m.inps.push ⟨d[2].getId, 1, 0, none⟩ }
        else
          m := { m with childInps := m.childInps.push (scope ++ d[2].getId, 1, none) }
        continue
      if !top then
        -- bound by the parent (`inst.x = e;`) and read as that expression
        let n := scope ++ d[2].getId
        let (m', w, ty) ← typeOfR m d[1]
        m := { m' with childInps := m'.childInps.push (n, w, ty) }
        continue
      let n := d[2].getId
      fresh n
      let (m', w, ty) ← typeOfR m d[1]
      m := m'
      match ty with
      | some st =>
        let ls := m.leaves st
        let omitted := omittedLeaves ls d[3] d[4]
        for f in omitted do
          unless ls.any (·.1 == f) do throwErrorAt d "{nm st} has no field {f}"
        for (f, fw, _) in ls do
          let pn := n.appendAfter ("_" ++ nm f)
          if omitted.contains f then m := { m with absent := m.absent.insert pn fw }
          else m := { m with inps := m.inps.push ⟨pn, fw, 0, none⟩ }
        m := m.addBundle n st n
      | none =>
        unless d[3].getNumArgs == 0 && d[4].getNumArgs == 0 do throwErrorAt d "`except`/`only` need a struct input"
        m := { m with inps := m.inps.push ⟨n, w, 0, none⟩ }
    | ``dReg | ``dRegU =>
      let n := stateName scope d[4].getId
      fresh n
      let (m', w, ty) ← typeOfR m d[2]
      m := m'
      let v ← if d.getKind == ``dReg then natLit d[8] else pure 0
      m := { m with regs := m.regs.push ⟨n, w, v, ty⟩ }
    | ``dWire =>
      let n := stateName scope d[4].getId
      fresh n
      let (m', w, ty) ← typeOfR m d[2]
      m := { m' with wires := m'.wires.push ⟨n, w, ← natLit d[8], ty⟩ }
    | ``dRegFile =>
      let n := stateName scope d[6].getId
      fresh n
      let (m1, a, _) ← typeOfR m d[2]
      let (m2, dw, ety) ← typeOfR m1 d[4]
      m := { m2 with arrs := m2.arrs.push (n, a, dw) }
      if let some t := ety then m := { m with arrTys := m.arrTys.insert n t }
    | ``dMethod =>
      if !top then
        if d[5].getNumArgs > 0 then throwErrorAt d "`with` is only for output ports"
        let n := scope ++ d[2].getId
        fresh n
        let (m', ty, body) ← typedBody m d[1] d[4]
        m := { m' with vals := m'.vals.insert n { params := #[], body, ty, scope } }
        continue
      let n := d[2].getId
      fresh n
      let (m', w, ty) ← typeOfR m d[1]
      m := m'
      -- `method T p = e with { f = v, … };` overrides top-level fields port by
      -- port; a nested override (`f.g = v`) is an ordinary `with` expression
      let (mbody, overrides) : Syntax × Array (Name × Syntax) :=
        if d[5].getNumArgs > 0 then (d[4], d[5][2].getSepArgs.map fun f => (f[0].getId, f[2]))
        else if d[4].getKind == ``eWith && ty.isSome &&
            d[4][3].getSepArgs.all (·[0].getId.isAtomic) then
          (d[4][0], d[4][3].getSepArgs.map fun f => (f[0].getId, f[2]))
        else (d[4], #[])
      match ty with
      | none =>
        unless overrides.isEmpty do throwErrorAt d "`with` needs a struct output"
        m := { m with outs := m.outs.push (⟨n, w, 0, none⟩, mbody) }
      | some st =>
        let ls := m.leaves st
        let omitted := omittedLeaves ls d[6] d[7]
        for (f, _) in overrides do
          unless (m.field? st f).isSome do throwErrorAt d "{nm st} has no field {f}"
        for f in omitted do
          unless ls.any (·.1 == f) do throwErrorAt d "{nm st} has no field {f}"
        let slice (e : Syntax) (hi lo : Nat) : Syntax :=
          Syntax.node .none ``eSlice #[e, mkAtom "[",
            Syntax.node .none ``eNum #[Syntax.mkNumLit (toString hi)], mkAtom ":",
            Syntax.node .none ``eNum #[Syntax.mkNumLit (toString lo)], mkAtom "]"]
        -- the body is elaborated once and each port slices it (elaborating
        -- it once per port made wide struct outputs very slow)
        let whole := Name.mkSimple ("value#" ++ nm n)
        m := { m with vals := m.vals.insert whole { params := #[], body := mbody, ty := some st, share := true } }
        let wholeRef := Syntax.node .none ``eId #[mkIdent whole]
        for (f, fw, lo) in ls do
          if omitted.contains f then continue
          let hi := lo + fw - 1
          -- an override of the top-level field that holds this leaf
          let ovr := overrides.findSome? fun (g, e) => do
            let (ghi, glo) ← m.field? st g
            if glo ≤ lo && hi ≤ ghi then some (e, ghi, glo) else none
          let body := match ovr with
            | some (e, ghi, glo) => if ghi == hi && glo == lo then e else slice e (hi - glo) (lo - glo)
            | none => slice wholeRef hi lo
          m := { m with outs := m.outs.push (⟨n.appendAfter ("_" ++ nm f), fw, 0, none⟩, body) }
    | ``dMethodFn | ``dFun =>
      if d.getKind == ``dMethodFn && top then
        throwErrorAt d "a method with arguments needs a caller; output ports take none"
      let n := scope ++ d[2].getId
      fresh n
      let ps := d[4].getSepArgs
      let (m', ty, body) ← typedBody m d[1] d[7]
      m := m'
      let mut widths := #[]
      for p in ps do
        if isInteger p[0] then widths := widths.push none
        else
          let (m', w, _) ← typeOfR m p[0]
          m := m'
          widths := widths.push (some w)
      let v : Val :=
        { params := ps.map (·[1].getId), paramTys := ps.map (structParam m ·[0]),
          paramWidths := widths, body, ty, scope }
      m := { m with vals := m.vals.insert n v }
    | ``dAction =>
      if top then throwErrorAt d "an Action method needs a caller; call it from a rule of a parent"
      let n := scope ++ d[2].getId
      fresh n
      let ps := d[4].getSepArgs.map fun p => (p[1].getId, structParam m p[0])
      m := { m with actions := m.actions.insert n { params := ps, body := d[7].getArgs, scope } }
    | ``dBind =>
      let n := scope ++ d[0].getId
      let some (_, w, ty) := m.childInps.find? (·.1 == n)
        | throwErrorAt d[0] "{d[0].getId} is not an input of a submodule"
      if m.vals.contains n then throwErrorAt d "{n} is already bound"
      let body := Syntax.node .none ``eAsc #[mkAtom "(", d[2], mkAtom " : ", bitType w, mkAtom ")"]
      m := { m with vals := m.vals.insert n { params := #[], body, ty, scope } }
    | ``dVal =>
      let n := scope ++ d[1].getId
      fresh n
      -- `Integer x = e;` with a compile-time e: a constant, like a parameter
      if isInteger d[0] then
        if let some k := evalInt? m.locals d[3] then
          m := { m with ints := m.ints.insert (scope ++ d[1].getId) k }
          continue
      let (m', ty, body) ← typedBody m d[0] d[3]
      m := { m' with vals := m'.vals.insert n { params := #[], body, ty, scope } }
    | ``dRule =>
      let n := scope ++ d[1].getId
      fresh n
      let guard := if d[2].getNumArgs > 0 then some d[2][1] else none
      m := { m with rules := m.rules.push ⟨n, guard, d[4].getArgs, scope⟩ }
    | ``dSched =>
      if top then
        if m.sched.isSome then throwErrorAt d "only one schedule"
        m := { m with sched := some d[1] }
      else
        if m.subScheds.contains scope then throwErrorAt d "only one schedule"
        m := { m with subScheds := m.subScheds.insert scope d[1] }
    | ``dInst =>
      let inst := scope ++ d[1].getId
      fresh inst
      let mk := d[3].getId
      let some (.module params body typeParams) := (bsvExt.getState (← getEnv)).find? mk
        | throwErrorAt d[3] "no module {mk}"
      -- the instance type's arguments bind the module's `type` parameters
      let targs := tyArgs d[0]
      unless targs.size == typeParams.size do
        throwErrorAt d[0] "{mk} takes {typeParams.size} type arguments"
      for (p, a) in typeParams.zip targs do
        let (m', w, k) ← typeOfR m a
        m := { m' with types := m'.types.insert (inst ++ p) (w, k) }
      let args := if d[4].getNumArgs > 0 then d[4][1].getSepArgs else #[]
      unless args.size == params.size do
        throwErrorAt d "{mk} takes {params.size} Integer arguments"
      for (p, a) in params.zip args do
        let some k := evalInt? m.locals a | throwErrorAt a "expected a compile-time Integer"
        m := { m with ints := m.ints.insert (inst ++ p) k }
      m := { m with insts := m.insts.push inst }
      m ← addDecls m body inst
    | _ => throwErrorAt d "unsupported declaration"
  if top then
    for (n, _, _) in m.childInps do
      unless m.vals.contains n do throwError "input {n} of a submodule is not bound; write `{n} = e;`"
  return { m with scope := m0.scope }

/-- Record new struct instances for every later module and file. -/
def registerGlobal (news : Array NewStruct) : CommandElabM Unit :=
  for (k, fs, tys) in news do
    unless (bsvExt.getState (← getEnv)).contains k do
      modifyEnv (bsvExt.addEntry · (k, .struct fs tys))

@[command_elab bsvTypedef] def elabTypedef : CommandElab := fun stx => do
  let name := stx[6].getId
  let members := stx[4].getArgs
  let params := if stx[7].getNumArgs > 0 then stx[7][1].getSepArgs.map (·[2].getId) else #[]
  unless params.isEmpty do
    modifyEnv (bsvExt.addEntry · (name, .template params members))
    return
  let m := withGlobals (← getEnv) .anonymous
  let mut fs := #[]
  let mut tys := #[]
  for mem in members do
    match resolveTy m {} mem[0] with
    | .ok (w, k, news) =>
      registerGlobal news
      fs := fs.push (mem[1].getId, w)
      if let some k := k then tys := tys.push (mem[1].getId, k)
    | .error e => throwErrorAt mem[0] e
  modifyEnv (bsvExt.addEntry · (name, .struct fs tys))

/-- `typedef S#(…) Alias;`: a name for a struct, vector or struct instance. -/
@[command_elab bsvAlias] def elabAlias : CommandElab := fun stx => do
  let m := withGlobals (← getEnv) .anonymous
  match resolveTy m {} stx[2] with
  | .error e => throwErrorAt stx[2] e
  | .ok (_, none, _) => throwErrorAt stx[2] "only a struct or vector type can be named"
  | .ok (_, some k, news) =>
    registerGlobal news
    let m := m.register news
    let fs := m.structs[k]?.getD #[]
    let tys := fs.filterMap fun (f, _) => (m.fieldTys[k ++ f]?).map (f, ·)
    modifyEnv (bsvExt.addEntry · (stx[3].getId, .struct fs tys))

/-- Elaborate a module whose declarations are all added as a design: the
    signature, one `Mem` per state element and port, the rules, the
    interfaces, the schedule and the design. -/
def elabDesign (m : Module) : CommandElabM Unit := do
  -- the ports are final: look them up in a table, not by scanning
  let m := { m with portIdx := m.portTable }
  let S : Ident := m.sig
  let rw ← widths m.regs
  let ww ← widths m.allWires
  let iw ← widths m.inps
  -- `ArrayShape.mk` with the depth computed, not the coercion from a pair:
  -- elaborating a hundred coerced shapes took tens of seconds
  let shapes : Array Term ← m.arrs.mapM fun (_, a, d) => `(XBlue.ArrayShape.mk $(quote a) $(quote d) $(quote (2 ^ a)) 8)
  elabCommand (← `(command| def $S : XBlue.Sig :=
    { regs := $rw, wires := $ww, inps := $iw, arrs := [$shapes,*] }))
  let place (field : Name) (ps : Array Port) : CommandElabM Unit := do
    for h : i in [0:ps.size] do
      let p := ps[i]
      let list := mkIdent (m.name ++ `signature ++ field)
      let wl : Term := quote p.width
      let il : Term := quote i
      elabCommand (← `(command| def $(m.ident p.name) : XBlue.Mem $list $wl :=
        XBlue.Common.memAt $list $il $wl (by rfl)))
  place `regs m.regs
  let m := { m with shareValues := true }
  place `wires m.allWires
  place `inps m.inps
  for h : i in [0:m.arrs.size] do
    let (n, _, _) := m.arrs[i]
    let mut mem ← `(XBlue.Mem.here)
    for _ in [0:i] do mem ← `(XBlue.Mem.there $mem)
    let shape := shapes[i]!
    let list := mkIdent (m.name ++ `signature ++ `arrs)
    elabCommand (← `(command| def $(m.ident n) : XBlue.Mem $list $shape := $mem))
  let mut ruleWrites : Std.HashMap Name (Array Name) := {}
  for r in m.rules do
    let n := r.name
    let guard := r.guard
    let m := { m with scope := r.scope }
    let (written, arrays) ← stmts m m.locals r.body
    ruleWrites := ruleWrites.insert n (names written ++ arrays.map (·.name))
    let ws ← (names written).mapM fun t => do
      writeOf m t (← assemble m t (written.filter (·.name == t)))
    let aws ← arrays.mapM (arrayWriteOf m)
    let act ← match guard, aws.isEmpty with
      | some g, true => do
        `(({ guard := $(← expr m m.locals g), writes := [$ws,*] } : XBlue.Action $S))
      | some g, false => do
        `(({ guard := $(← expr m m.locals g), writes := [$ws,*], arrayWrites := [$aws,*] } : XBlue.Action $S))
      | none, true => `(({ writes := [$ws,*] } : XBlue.Action $S))
      | none, false => `(({ writes := [$ws,*], arrayWrites := [$aws,*] } : XBlue.Action $S))
    elabCommand (← `(command| def $(m.ident (`rules ++ n)) : XBlue.Action $S := $act))
  let outs ← m.outs.mapM fun (p, e) => do writeOf m p.name (← expr m m.locals e)
  elabCommand (← `(command| def $(m.ident `interfaces) : XBlue.Action $S :=
    { writes := [$outs,*] }))
  let some sc := m.sched | return
  ruleWrites := ruleWrites.insert `interfaces (m.outs.map (·.1.name))
  let m := { m with ruleWrites }
  let (st, ⟨used, splits⟩) ← (schedTerm m .anonymous sc).run {}
  -- the wires each rule reads, from its elaborated `Action`
  let ns := (← getCurrNamespace) ++ m.name
  let wireOf : Std.HashMap Name Name :=
    m.allWires.foldl (fun acc p => acc.insert (ns ++ p.name) p.name) {}
  let wireSet : Std.HashSet Name := wireOf.fold (fun acc k _ => acc.insert k) {}
  let mut cache : Std.HashMap Name (Array Name) := {}
  let mut reads : Std.HashMap Name (Array Name) := {}
  for r in (m.rules.map (·.name)).push `interfaces do
    let c := if r == `interfaces then ns ++ `interfaces else ns ++ `rules ++ r
    let (rs, cache') := wireReads (← getEnv) wireSet (ns ++ `values) cache c
    cache := cache'
    let own := ruleWrites[r]?.getD #[]
    reads := reads.insert r ((rs.filterMap (wireOf[·]?)).filter (!own.contains ·))
  -- `interfaces` runs first unless the schedule places it
  let (order, splits) := if used.contains `interfaces then (used, splits)
    else (#[`interfaces] ++ used, splits.map (fun (a, b, c, p, s) => (a + 1, b + 1, c + 1, p, s))
      |>.push (0, 1, used.size + 1, false, sc))
  for r in m.rules do
    match (used.filter (· == r.name)).size with
    | 0 => throwErrorAt sc "rule {r.name} is not in the schedule"
    | 1 => pure ()
    | k => throwErrorAt sc "rule {r.name} appears {k} times in the schedule; each rule fires once per cycle"
  if (used.filter (· == `interfaces)).size > 1 then
    throwErrorAt sc "interfaces appears more than once in the schedule"
  checkWireOrder m reads order splits
  elabCommand (← `(command| def $(m.ident `schedule) : XBlue.Sched $S := $st))
  let outList ← m.outs.mapM fun (p, _) => do
    let wl : Term := quote p.width
    `(⟨$wl, $(m.ident p.name)⟩)
  let rn ← namesTerm (m.regs.map (·.name))
  let wn ← namesTerm (m.allWires.map (·.name))
  let inn ← namesTerm (m.inps.map (·.name))
  let ri ← initTerm m.regs
  let wi ← initTerm m.allWires
  let full ← if used.contains `interfaces then pure st else
    `(XBlue.Sched.seq (XBlue.Sched.rule "interfaces" $(m.ident `interfaces)) $(m.ident `schedule))
  let clk : Term ← match m.clock with
    | some c => `(some $(quote c.toString))
    | none => `(none)
  elabCommand (← `(command| def $(m.ident `clockPort) : Option String := $clk))
  elabCommand (← `(command| def $(m.ident `design) : XBlue.Design $S :=
    { regNames := $rn, wireNames := $wn, inpNames := $inn, outputs := [$outList,*],
      reset := $ri, wireInit := $wi, sched := $full }))

/-- A module with a `schedule` and no parameters is a design; any other is
    used through instances (or `xblue module M = …` specializations). -/
@[command_elab bsvModule] def elabModule : CommandElab := fun stx => do
  let decls ← expandDecoupled stx[5].getArgs
  let mut params := #[]
  let mut typeParams := #[]
  for p in (if stx[3].getNumArgs > 0 then stx[3][1].getSepArgs else #[]) do
    if p.getKind == ``pNum then params := params.push p[2].getId
    else if isInteger p[0] then params := params.push p[1].getId
    else if p[0].getKind == ``tName && p[0][0].getId == `type && (tyArgs p[0]).isEmpty then
      typeParams := typeParams.push p[1].getId
    else throwErrorAt p "module parameters are `Integer n`, `numeric type n` or `type t`"
  modifyEnv (bsvExt.addEntry · (stx[2].getId, .module params decls typeParams))
  -- A design has a schedule, no parameters, and nothing that needs a caller.
  unless decls.any (·.getKind == ``dSched) do return
  unless params.isEmpty && typeParams.isEmpty do return
  if decls.any (fun d => d.getKind == ``dAction || d.getKind == ``dMethodFn) then return
  elabDesign (← addDecls (withGlobals (← getEnv) stx[2].getId) decls .anonymous)

/-- `xblue module M = T#(types) mkGeneric(ints) except {ports};`: the generic
    module as a design, its parameters bound, the listed ports removed (a
    removed input reads as zero; a removed output is not an output). -/
@[command_elab bsvSpecialize] def elabSpecialize : CommandElab := fun stx => do
  let mk := stx[5].getId
  let some (.module params decls typeParams) := (bsvExt.getState (← getEnv)).find? mk
    | throwErrorAt stx[5] "no module {mk}"
  let mut m := withGlobals (← getEnv) stx[2].getId
  let targs := tyArgs stx[4]
  unless targs.size == typeParams.size do
    throwErrorAt stx[4] "{mk} takes {typeParams.size} type arguments"
  for (p, a) in typeParams.zip targs do
    let (m', w, k) ← typeOfR m a
    m := { m' with types := m'.types.insert p (w, k) }
  let args := if stx[6].getNumArgs > 0 then stx[6][1].getSepArgs else #[]
  unless args.size == params.size do
    throwErrorAt stx "{mk} takes {params.size} Integer arguments"
  for (p, a) in params.zip args do
    let some k := evalInt? {} a | throwErrorAt a "expected a compile-time Integer"
    m := { m with ints := m.ints.insert p k }
  unless decls.any (·.getKind == ``dSched) do throwErrorAt stx[5] "{mk} has no schedule"
  if decls.any (fun d => d.getKind == ``dAction || d.getKind == ``dMethodFn) then
    throwErrorAt stx[5] "{mk} has methods that need a caller"
  m ← addDecls m decls .anonymous
  for o in (if stx[7].getNumArgs > 0 then stx[7][2].getSepArgs else #[]) do
    let n := o.getId
    if let some p := m.inps.find? (·.name == n) then
      m := { m with inps := m.inps.filter (·.name != n), absent := m.absent.insert n p.width }
    else if m.outs.any (·.1.name == n) then
      m := { m with outs := m.outs.filter (·.1.name != n) }
    else throwErrorAt o "{mk} has no port {n}"
  elabDesign m

end XBlue.BSV
