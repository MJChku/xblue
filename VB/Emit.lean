-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import VB.Syntax
import Std.Data.HashSet

/-!
# SystemVerilog emission

`Module.toSV` prints a module as SystemVerilog that `VB.Parse` reads back
and Verilator and Yosys accept. Every expression is printed so that its
SystemVerilog width and value are those of the VB node, whatever its
context:

* operands of a same-width operator are printed at that width, and every
  operator is parenthesized;
* width changes are self-determined: `{n'h0, e}` for zero extension,
  `n'({e})` (a size cast of a self-determined concatenation) for truncation,
  `$unsigned(n'($signed({e})))` for sign extension, `n'({e} >> k)` for an
  extraction from anything but a variable;
* size casts are parenthesized (Yosys 0.70 misreads `~1'(e)`);
* signed operators appear as `$signed` operands under `$unsigned`;
* everything is unsigned at declaration.

Round trip: `parse (emit m)` elaborates to a module with the same
interface, registers and memories whose combinational and next-state
functions agree with `m` (`vb roundtrip` checks this on random states and
inputs; the elaborated ASTs differ only in how extensions are spelled).
-/

namespace VB

def hexOf (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

def constSV (w : Nat) (n : Nat) : String := s!"{w}'h{hexOf n}"

structure Names where
  vars : Array String
  mems : Array String

def Names.var (ns : Names) (x : VarId) : String := ns.vars.getD x s!"_vb_undef{x}"
def Names.mem (ns : Names) (m : MemId) : String := ns.mems.getD m s!"_vb_undefm{m}"

/-- Is the expression printed as a plain (selectable) name? -/
def Expr.isName : {w : Nat} → Expr w → Bool
  | _, .var _ _ => true
  | _, .mem _ _ _ => true
  | _, _ => false

mutual
partial def Expr.sv (ns : Names) : {w : Nat} → Expr w → String
  | w, .const v => if w == 0 then "" else constSV w v.toNat
  | _, .var x _ => ns.var x
  | _, .mem m _ a => s!"{ns.mem m}[{a.sv ns}]"
  | _, .un .not e => s!"(~{e.sv ns})"
  | _, .un .neg e => s!"(-{e.sv ns})"
  | _, .bin op a b =>
      let x := a.sv ns
      let y := b.sv ns
      match op with
      | .add => s!"({x} + {y})" | .sub => s!"({x} - {y})" | .mul => s!"({x} * {y})"
      | .udiv => s!"({x} / {y})" | .umod => s!"({x} % {y})"
      | .sdiv => s!"$unsigned($signed({x}) / $signed({y}))"
      | .srem => s!"$unsigned($signed({x}) % $signed({y}))"
      | .and => s!"({x} & {y})" | .or => s!"({x} | {y})" | .xor => s!"({x} ^ {y})"
  | _, .cmp op a b =>
      let x := a.sv ns
      let y := b.sv ns
      match op with
      | .eq => s!"({x} == {y})" | .ne => s!"({x} != {y})"
      | .ult => s!"({x} < {y})" | .ule => s!"({x} <= {y})"
      | .slt => s!"($signed({x}) < $signed({y}))" | .sle => s!"($signed({x}) <= $signed({y}))"
  | _, .red op e =>
      match op with
      | .and => s!"(&{e.sv ns})" | .or => s!"(|{e.sv ns})" | .xor => s!"(^{e.sv ns})"
  | _, .shift op e n =>
      match op with
      | .shl => s!"({e.sv ns} << {n.sv ns})"
      | .lshr => s!"({e.sv ns} >> {n.sv ns})"
      | .ashr => s!"$unsigned($signed({e.sv ns}) >>> {n.sv ns})"
  | _, .mux c t e => s!"({c.sv ns} ? {t.sv ns} : {e.sv ns})"
  | _, e@(.concat _ _) =>
      let parts := (e.catParts ns).filter (· != "")
      "{" ++ ", ".intercalate parts ++ "}"
  | _, .repl n (w := w) e => if n == 0 || w == 0 then "" else s!"\{{n}\{{e.sv ns}}}"
  | v, .zext _ (w := w) e =>
      if v == w then e.sv ns
      else if w == 0 then constSV v 0
      else if v > w then s!"\{{constSV (v - w) 0}, {e.sv ns}}"
      else e.trunc ns v
  | v, .sext _ (w := w) e =>
      if v == w then e.sv ns
      else if w == 0 then constSV v 0
      else if v > w then s!"$unsigned({v}'($signed(\{{e.sv ns}})))"
      else e.trunc ns v
  | v, .extract lo _ (w := w) e =>
      if lo == 0 && v == w then e.sv ns
      else if e.isName && lo + v ≤ w && w > 1 then
        s!"{e.sv ns}[{lo + v - 1}:{lo}]"
      else s!"({v}'(\{{e.sv ns}} >> {lo}))"
  | v, .dynExtract _ e o => s!"({v}'(\{{e.sv ns}} >> {o.sv ns}))"

/-- The low `v` bits of `e` (`v` less than `e`'s width). -/
partial def Expr.trunc (ns : Names) {w : Nat} (e : Expr w) (v : Nat) : String :=
  if e.isName && w > 1 then s!"{e.sv ns}[{v - 1}:0]" else s!"({v}'(\{{e.sv ns}}))"

partial def Expr.catParts (ns : Names) {w : Nat} : Expr w → List String
  | .concat a b => a.catParts ns ++ b.catParts ns
  | e => [e.sv ns]
end

def LVal.sv (ns : Names) (widthOf : VarId → Nat) (memW : MemId → Nat) : LVal → String
  | .var x lo v =>
      if lo == 0 && v == widthOf x then ns.var x else s!"{ns.var x}[{lo + v - 1}:{lo}]"
  | .dyn x v o => s!"{ns.var x}[{o.sv ns} +: {v}]"
  | .mem m a lo v =>
      if lo == 0 && v == memW m then s!"{ns.mem m}[{a.sv ns}]"
      else s!"{ns.mem m}[{a.sv ns}][{lo + v - 1}:{lo}]"

def Stmt.sv (ns : Names) (widthOf : VarId → Nat) (memW : MemId → Nat) (ind : String) : Stmt → String
  | .skip => ""
  | .seq a b => a.sv ns widthOf memW ind ++ b.sv ns widthOf memW ind
  | .ite c t e =>
      let tb := t.sv ns widthOf memW (ind ++ "  ")
      let eb := e.sv ns widthOf memW (ind ++ "  ")
      s!"{ind}if ({c.sv ns}) begin\n{tb}{ind}end" ++
        (if eb == "" then "\n" else s!" else begin\n{eb}{ind}end\n")
  | .assign nb lv e =>
      s!"{ind}{lv.sv ns widthOf memW} {if nb then "<=" else "="} {e.sv ns};\n"

def rangeSV (w : Nat) : String := if w == 1 then "" else s!"[{w - 1}:0] "

/-- Print a module. `portNames name` gives the input and output port names
    of an instantiated module, by position. -/
def Module.toSV (m : Module) (portNames : String → Array String × Array String) : String := Id.run do
  let ns : Names := ⟨m.vars.map (·.name), m.mems.map (·.name)⟩
  let widthOf (x : VarId) : Nat := (m.vars.getD x default).width
  let memW (k : MemId) : Nat := (m.mems.getD k default).width
  -- which variables are written procedurally (declared `logic`)
  let mut procW : Array Bool := Array.replicate m.vars.size false
  for it in m.comb do
    if let .proc ws _ := it then
      for x in ws do procW := procW.set! x true
  let isLogic (x : VarId) : Bool := procW.getD x false || (m.vars.getD x default).isState
  let isPort (x : VarId) : Bool := m.inputs.contains x || m.outputs.contains x
  -- variables something mentions; the others (wires left over after simplification) are not declared
  let mentioned : Std.HashSet VarId := Id.run do
    let mut s : Std.HashSet VarId := {}
    for it in m.comb do
      match it with
      | .assign lv e => s := (lv.target.toList ++ lv.reads ++ e.reads).foldl (·.insert ·) s
      | .proc ws b => s := (ws ++ b.reads ++ b.writes).foldl (·.insert ·) s
      | .instOut _ _ lv => s := (lv.target.toList ++ lv.reads).foldl (·.insert ·) s
    for b in m.seq do
      s := (b.body.reads ++ b.body.writes).foldl (·.insert ·) s
    for inst in m.insts do
      for a in inst.ins do s := a.e.reads.foldl (·.insert ·) s
      for o in inst.outs do
        if let some lv := o then s := (lv.target.toList ++ lv.reads).foldl (·.insert ·) s
    return s
  let mut out := s!"module {m.name} (\n"
  let ports := m.inputs.toList.map (fun x => s!"  input wire {rangeSV (widthOf x)}{ns.var x}") ++
    m.outputs.toList.map (fun x =>
      s!"  output {if isLogic x then "logic" else "wire"} {rangeSV (widthOf x)}{ns.var x}")
  out := out ++ ",\n".intercalate ports ++ "\n);\n"
  for h : x in [0:m.vars.size] do
    if !isPort x && (mentioned.contains x || m.vars[x].isState) then
      let d := m.vars[x]
      out := out ++ s!"  {if isLogic x then "logic" else "wire"} {rangeSV d.width}{d.name};\n"
  for k in m.mems do
    out := out ++ s!"  logic {rangeSV k.width}{k.name} [0:{k.depth - 1}];\n"
  for it in m.comb do
    match it with
    | .assign lv e =>
        out := out ++ s!"  assign {lv.sv ns widthOf memW} = {e.sv ns};\n"
    | .proc ws body =>
        out := out ++ "  always_comb begin\n"
        for x in ws do
          out := out ++ s!"    {ns.var x} = {constSV (widthOf x) 0};\n"
        out := out ++ body.sv ns widthOf memW "    " ++ "  end\n"
    | .instOut .. => pure ()
  for inst in m.insts do
    let (ins, outs) := portNames inst.module
    let cs := (List.range ins.size).map (fun i =>
        s!"    .{ins[i]!}({(inst.ins.getD i default).e.sv ns})") ++
      (List.range outs.size).map (fun j =>
        match inst.outs.getD j none with
        | some lv => s!"    .{outs[j]!}({lv.sv ns widthOf memW})"
        | none => s!"    .{outs[j]!}()")
    out := out ++ s!"  {inst.module} {inst.name} (\n" ++ ",\n".intercalate cs ++ "\n  );\n"
  for b in m.seq do
    out := out ++ s!"  always_ff @(posedge {b.clock}) begin\n" ++ b.body.sv ns widthOf memW "    " ++
      "  end\n"
  return out ++ "endmodule\n"

/-- Print every module of a design. -/
def Design.toSV (d : Design) : String :=
  let portNames (n : String) : Array String × Array String :=
    match d.find? n with
    | some c => (c.inputs.map fun x => (c.vars.getD x default).name,
                 c.outputs.map fun x => (c.vars.getD x default).name)
    | none => (#[], #[])
  "\n".intercalate (d.mods.toList.map (·.toSV portNames))

end VB
