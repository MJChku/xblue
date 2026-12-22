-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import XBlue.Emit.MemoTranslate
import XBlue.Emit.CachedCheck
import XBlue.Emit.Names
import XBlue.Emit.Shapes
import VB.RoundTrip
import VB.Emit
import Std.Data.HashMap

/-!
# SystemVerilog emission through `VB`

A design's expressions are DAGs: a value is built once and read wherever it
is used, so the expression *tree* of a rule can be far larger than the
objects it is made of. Emission therefore

1. lowers with `Lower.Fast.sched` (the walk of `lowerFast`) translating each
   expression node once per rule (`toVBMemo`, memoized on object identity),
   so the `VB` module shares exactly as the design does;
2. hoists every `VB` node reached more than once into a wire `_s<k>`
   (`hoist`), placed before the first combinational item that reads it;
3. simplifies the core (`optCore`, `VB.optimize_equiv`: folds constants and copies, drops
   dead wires, inlines small single-use wires, names the wires after the rules);
4. prints the core with `VB.Module.toSV`, inside a wiring-only shell module
   (a `VB.Module` whose only item is the core instance) with the design's
   own port names and the caller's clock and reset convention.

Steps 1–2 change only how the module is built and spelled, not what it
computes; they are checked at emit time (`hoistCheck`, proved sound). Step 3 is
proved (`emittedTopOpt_correct`).
`XBlue/PROOF-TODO.md` (package E1) states the theorem that would replace the
check.
-/

namespace XBlue
namespace Emit

open Std
open VB (VarId CombItem Stmt LVal)

variable {S : Sig}

/-! ## Translation with sharing -/

/-- Node address to its translation (type-erased), for one naming. -/
structure Memo where
  ns : USize := 0
  map : HashMap USize NonScalar := {}

mutual
unsafe def toVBWith (vid : ∀ w, Src S w → VarId) {w : Nat} (e : RExpr S w) :
    StateM (HashMap USize NonScalar) (VB.Expr w) := do
  let p := ptrAddrUnsafe e
  if let some r := (← get)[p]? then return unsafeCast r
  let r ← toVBNode vid e
  modify (·.insert p (unsafeCast r))
  return r

unsafe def toVBNode (vid : ∀ w, Src S w → VarId) : {w : Nat} → RExpr S w →
    StateM (HashMap USize NonScalar) (VB.Expr w)
  | _, .const v => pure (.const v)
  | w, .var v => pure (.var (vid w v) w)
  | _, .binop op a b => return op.toVB (← toVBWith vid a) (← toVBWith vid b)
  | _, .cmp op a b => return op.toVB (← toVBWith vid a) (← toVBWith vid b)
  | _, .mulWide (w := w) a b =>
      return .bin .mul (.zext (w + w) (← toVBWith vid a)) (.zext (w + w) (← toVBWith vid b))
  | _, .notOp a => return .un .not (← toVBWith vid a)
  | _, .slice e hi lo => return .extract lo (sliceWidth hi lo) (← toVBWith vid e)
  | _, .concat a b => return .concat (← toVBWith vid a) (← toVBWith vid b)
  | _, .mux c t e => return .mux (← toVBWith vid c) (← toVBWith vid t) (← toVBWith vid e)
  | _, .repeat_ (w := w) n e => return .zext (n * w) (.repl n (← toVBWith vid e))
  | _, .sext e target _ => return .sext target (← toVBWith vid e)
  | _, .zext e target _ => return .zext target (← toVBWith vid e)
  | _, .dynSlice arg idx selWidth =>
      return .dynExtract selWidth (← toVBWith vid arg) (← toVBWith vid idx)
  | _, .dynUpdate arg idx val =>
      return Expr.setSliceVB (← toVBWith vid arg) (← toVBWith vid idx) (← toVBWith vid val)
  | _, @Expr.aread _ _ dw mw memory index =>
      return .mem (Lower.Fast.mid mw memory) dw (← toVBWith vid index)
end

/-- `Expr.toVB … Fast.mid`, sharing as the input does. The memo is kept
    while the naming `ν` (one rule's prestate) is the same object. -/
unsafe def toVBMemo {w : Nat} (e : RExpr S w) (ν : Lower.Fast.NS) : StateM Memo (VB.Expr w) := do
  let st ← get
  let key := ptrAddrUnsafe ν
  let map := if st.ns == key then st.map else {}
  let (r, map) := (toVBWith ν.vid e).run map
  set ({ ns := key, map } : Memo)
  return r

/-! ## Hoisting shared nodes -/

/-- How often each node is reached, counting a node's children only once. -/
unsafe def countNode {w : Nat} (e : VB.Expr w) : StateM (HashMap USize Nat) Unit := do
  let p := ptrAddrUnsafe e
  match (← get)[p]? with
  | some n => modify (·.insert p (n + 1))
  | none =>
    modify (·.insert p 1)
    match w, e with
    | _, .const _ | _, .var _ _ => pure ()
    | _, .mem _ _ a => countNode a
    | _, .un _ a => countNode a
    | _, .red _ a => countNode a
    | _, .repl _ a => countNode a
    | _, .zext _ a => countNode a
    | _, .sext _ a => countNode a
    | _, .extract _ _ a => countNode a
    | _, .bin _ a b => do countNode a; countNode b
    | _, .cmp _ a b => do countNode a; countNode b
    | _, .shift _ a b => do countNode a; countNode b
    | _, .concat a b => do countNode a; countNode b
    | _, .dynExtract _ a b => do countNode a; countNode b
    | _, .mux c t f => do countNode c; countNode t; countNode f

structure HoistState where
  /-- hoisted node → its wire -/
  done : HashMap USize VarId := {}
  /-- new variables (name, width), numbered from `base` -/
  vars : Array VB.VarDecl := #[]
  /-- assignments to emit before the current item -/
  pending : Array CombItem := #[]

unsafe def hoistNode (counts : HashMap USize Nat) (base : Nat) {w : Nat} (e : VB.Expr w) :
    StateM HoistState (VB.Expr w) := do
  let p := ptrAddrUnsafe e
  if let some x := (← get).done[p]? then return .var x w
  let rebuild : StateM HoistState (VB.Expr w) := match e with
    | .const v => pure (.const v)
    | .var x v => pure (.var x v)
    | .mem m v a => return .mem m v (← hoistNode counts base a)
    | .un op a => return .un op (← hoistNode counts base a)
    | .red op a => return .red op (← hoistNode counts base a)
    | .repl n a => return .repl n (← hoistNode counts base a)
    | .zext v a => return .zext v (← hoistNode counts base a)
    | .sext v a => return .sext v (← hoistNode counts base a)
    | .extract lo v a => return .extract lo v (← hoistNode counts base a)
    | .bin op a b => return .bin op (← hoistNode counts base a) (← hoistNode counts base b)
    | .cmp op a b => return .cmp op (← hoistNode counts base a) (← hoistNode counts base b)
    | .shift op a b => return .shift op (← hoistNode counts base a) (← hoistNode counts base b)
    | .concat a b => return .concat (← hoistNode counts base a) (← hoistNode counts base b)
    | .dynExtract v a b => return .dynExtract v (← hoistNode counts base a) (← hoistNode counts base b)
    | .mux c t f =>
        return .mux (← hoistNode counts base c) (← hoistNode counts base t) (← hoistNode counts base f)
  let leaf := match e with | .const _ | .var _ _ => true | _ => false
  if leaf || counts.getD p 0 < 2 then rebuild else
    let r ← rebuild
    let st ← get
    let x := base + st.vars.size
    set { st with
      vars := st.vars.push { name := s!"_s{st.vars.size}", width := w }
      pending := st.pending.push (.assign (.var x 0 w) r)
      done := st.done.insert p x }
    return .var x w

unsafe def hoistLVal (counts : HashMap USize Nat) (base : Nat) : LVal → StateM HoistState LVal
  | .var x lo v => pure (.var x lo v)
  | .dyn x v o => return .dyn x v (← hoistNode counts base o)
  | .mem m a lo v => return .mem m (← hoistNode counts base a) lo v

unsafe def hoistStmt (counts : HashMap USize Nat) (base : Nat) : Stmt → StateM HoistState Stmt
  | .skip => pure .skip
  | .seq a b => return .seq (← hoistStmt counts base a) (← hoistStmt counts base b)
  | .ite c t f =>
      return .ite (← hoistNode counts base c) (← hoistStmt counts base t) (← hoistStmt counts base f)
  | .assign nb lv e => return .assign nb (← hoistLVal counts base lv) (← hoistNode counts base e)

/-- Every node reached twice or more (in the combinational items) becomes a
    wire `_s<k>`, assigned just before the first item that reads it. -/
unsafe def hoist (m : VB.Module) : VB.Module := Id.run do
  let counts : HashMap USize Nat := Id.run do
    let mut c : StateM (HashMap USize Nat) Unit := pure ()
    for it in m.comb do
      match it with
      | .assign _ e => c := do c; countNode e
      | _ => pure ()
    return (c.run {}).2
  let base := m.vars.size
  let mut st : HoistState := {}
  let mut comb : Array CombItem := #[]
  for it in m.comb do
    let (it', st') := (match it with
      | .assign lv e => return .assign (← hoistLVal counts base lv) (← hoistNode counts base e)
      | .proc ws b => return .proc ws (← hoistStmt counts base b)
      | i => pure i : StateM HoistState CombItem).run { st with pending := #[] }
    comb := comb ++ st'.pending |>.push it'
    st := st'
  let m' := { m with vars := m.vars ++ st.vars, comb := comb }
  return { m' with outDeps := VB.outDeps m' (fun _ _ => #[]) }

/-! ## The emitted core -/

unsafe def lowerSharedImpl (d : Design S) (moduleName : String) : VB.Module :=
  let r := (Lower.Fast.sched (M := StateM Memo) toVBMemo d d.sched (Lower.Fast.init S) ⟨[], [], 0⟩).run' {}
  hoist (Lower.assemble d moduleName (Lower.Fast.body d (Id.run r)))

/-- The lowered module, built with sharing (`lowerSharedImpl`). Opaque: its
    agreement with `Lower.lower` is checked by co-simulation, not proved. -/
@[implemented_by lowerSharedImpl]
opaque lowerShared (d : Design S) (moduleName : String) : VB.Module

/-! ## Simplification -/

/-- Wires inlined into their only reader up to this many expression nodes. -/
def optLimit : Nat := 12

/-- Wires of at most this many nodes are repeated where they are read instead of named (`1`:
    none, only constants and variables are propagated). Repeating selections and comparisons
    (`3`) is more compact but changes Yosys's netlist before ABC by up to 1% on the L1, so it
    is off. -/
def optCheap : Nat := 1

/-- The shared core, simplified (`VB.Module.optimize`: constants and copies folded, dead wires
    dropped, small single-use wires inlined, wires named after the rules). The result is
    equivalent to the input whatever the names (`VB.optimize_equiv`). -/
def optCore (d : Design S) (core0 : VB.Module) (cfg : VB.PPARewrite.Config := {}) : VB.Module :=
  let tbl := hintTable (bindHints d d.sched).toArray core0
  core0.optimize optLimit optCheap (keepWire tbl) (fun x => !tbl.contains x) (fun m => optNames tbl m) cfg

/-! ## Shells -/

/-- How the shell drives the core's `rst`. -/
inductive Reset where
  /-- tied low (the design handles its own reset input) -/
  | none
  /-- an active-low input of this name (bsc's `RST_N`) -/
  | activeLow (name : String)

/-- A wiring-only module `name` around `core` (a lowered module: inputs
    `clk`, `rst`, then the design's): the clock inputs `clocks` (the first
    drives the core's `clk`; none: `clk` tied low), the reset input if any,
    then the design's ports under their own names. A clock that is also a
    design input is not repeated. -/
def shell (core : VB.Module) (name : String) (clocks : List String) (rst : Reset) : VB.Module := Id.run do
  let decl (x : VarId) : VB.VarDecl :=
    { name := (core.vars.getD x default).name, width := (core.vars.getD x default).width }
  let userIns := core.inputs.toList.drop 2
  let isUser (c : String) : Bool := userIns.any fun x => (decl x).name == c
  let mut vars : Array VB.VarDecl := #[]
  let mut inputs : Array VarId := #[]
  for c in clocks do
    unless isUser c do
      vars := vars.push { name := c, width := 1 }
      inputs := inputs.push (vars.size - 1)
  let rstE : VB.AnyExpr ← match rst with
    | .none => pure ⟨1, .const 0⟩
    | .activeLow n => do
        vars := vars.push { name := n, width := 1 }
        inputs := inputs.push (vars.size - 1)
        pure ⟨1, .un .not (.var (vars.size - 1) 1)⟩
  let mut ins : Array VB.AnyExpr := #[⟨1, .const 0⟩, rstE]
  for x in userIns do
    let dx := decl x
    vars := vars.push dx
    inputs := inputs.push (vars.size - 1)
    ins := ins.push ⟨dx.width, .var (vars.size - 1) dx.width⟩
  if let some c := clocks.head? then
    if let some k := vars.findIdx? (·.name == c) then
      ins := ins.set! 0 ⟨1, .var k 1⟩
  let mut outputs : Array VarId := #[]
  let mut outs : Array (Option LVal) := #[]
  let mut comb : Array CombItem := #[]
  for h : j in [0:core.outputs.size] do
    let dx := decl core.outputs[j]
    vars := vars.push dx
    outputs := outputs.push (vars.size - 1)
    outs := outs.push (some (.var (vars.size - 1) 0 dx.width))
    comb := comb.push (.instOut 0 j (.var (vars.size - 1) 0 dx.width))
  let m : VB.Module :=
    { name, vars, inputs, outputs, comb
      insts := #[{ name := "core", module := core.name, ins, outs }] }
  return { m with outDeps := VB.outDeps m (fun _ j => core.outDeps.getD j #[]) }

/-- SystemVerilog of a core and its shell. -/
def toSV (core shell : VB.Module) : String :=
  VB.Design.toSV ⟨#[core, shell]⟩

/-- Emit design `d` as module `name` (core `name ++ coreSuffix`) with the
    given clock and reset convention. Fails if the lowered names collide.
    `simplify := false` prints the shared lowering as it is (for measuring the
    simplification; `emittedTop_correct`), `true` the simplified core
    (`emittedTopOpt_correct`). -/
def emit (d : Design S) (name : String) (clocks : List String) (rst : Reset)
    (coreSuffix : String := "_core") (simplify : Bool := true) : Except String String := do
  let core0 := lowerShared d (name ++ coreSuffix)
  -- translation validation: the sharing and the memoized translation are checked
  -- against the direct lowering (`hoistCheck_sound`, `lowerShared_correct`)
  unless hoistCheck (Lower.lowerFast d (name ++ coreSuffix)) core0 do
    throw s!"{name}: the emitted core is not a sharing of the direct lowering (hoistCheck failed)"
  unless Lower.wellNamed core0 do
    throw s!"{name}: lowered names are not distinct (a user name collides with clk, rst, _t<k>, _s<k> or <wire>_init)"
  -- verified simplification (`VB.optimize_equiv`)
  let core := if simplify then optCore d core0 else core0
  unless Lower.wellNamed core do
    throw s!"{name}: simplified names are not distinct"
  let sh := shell core name clocks rst
  -- the shell is checked against `ShellShape` (proved equivalent to its core, `shell_equiv`)
  -- and its clock/reset/port convention (a check)
  unless shellShapeb core sh do
    throw s!"{name}: the shell is not a wiring-only shell around the core (shellShapeb failed)"
  unless shellPortsb core sh clocks.head? (match rst with | .none => none | .activeLow n => some n) do
    throw s!"{name}: the shell's clock/reset/port wiring differs from the convention (shellPortsb failed)"
  let txt := toSV core sh
  -- the printer is checked, not proved: the text is read back with VB and compared
  if let some e := VB.Design.roundTripText ⟨#[core, sh]⟩ txt then
    throw s!"{name}: round trip of the emitted SV failed: {e}"
  return txt

/-- The design as module `<name>_rules` (core `<name>_rules_core`): clocked
    by `clock` (or the given clocks) when it has registers, `rst` tied low (a
    design's own `reset` input, if any, is handled by its rules). -/
def emitRulesE (d : Design S) (name : String) (clocks : List String := [])
    (simplify : Bool := true) : Except String String :=
  let clocks := if clocks.isEmpty && !S.regs.isEmpty then ["clock"] else clocks
  emit d (name ++ "_rules") clocks .none "_core" simplify

/-- `emitRulesE`, with an error as an SV comment. -/
def emitRules (d : Design S) (name : String) (clock : Option String := none)
    (simplify : Bool := true) : String :=
  match emitRulesE d name clock.toList simplify with
  | .ok s => s
  | .error e => panic! s!"emission failed: {e}"

end Emit
end XBlue
