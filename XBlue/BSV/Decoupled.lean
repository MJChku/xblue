-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Lean

/-!
  XBlue.BSVDecoupled — Decoupled (valid/ready) interfaces, by rewriting.

  `interface Decoupled#(T) p;` declares a producer port: the module drives
  `p.valid` and `p.bits` (outputs `p_valid`, `p_bits_*`) and reads
  `p.ready` (input `p_ready`). `interface Flipped#(Decoupled#(T)) p;` is the
  consumer side: inputs `p_valid`, `p_bits_*`, output `p_ready`. `except {…}`
  and `only {…}` after the name apply to the `bits` ports, as on a struct
  `input` or `method`.

  The module drives its outward fields with `p.f = e;` (an output, as
  `method … p_f = e;` at that place), reads any field as `p.valid`,
  `p.ready`, `p.bits` (`p.bits.x` for a field of it), and `p.fire` is
  `p.ready && p.valid`. A driven field reads as its expression, like a
  named value. `inst.p.fire` is the same for a child instance's flat
  `inst.p_valid`/`inst.p_ready`.

  `mkConnection(src, dst);` connects a producer to a consumer:
  `dst.valid = src.valid; dst.bits = src.bits; src.ready = dst.ready;`.
  Each side is one of this module's Decoupled ports (a `Flipped` one is a
  source, a plain one a sink) or a child's port prefix `inst.p`, whose flat
  `inst.p_valid`/`_ready`/`_bits` inputs are bound and outputs read.

  Nothing is implicit: firing stays explicit in rules and guards. The
  rewriting runs on a module's declarations before anything else
  (`expandDecoupled`), so the elaborated module, its recorded form for
  instances and specializations, and the emitted ports are exactly those of
  the flat spelling.
-/

namespace XBlue.BSV

open Lean

namespace Decoupled

/-- A declared Decoupled port of the module being expanded. -/
structure Port where
  name : Name
  /-- `Flipped#(Decoupled#(T))`: valid and bits come in, ready goes out. -/
  flipped : Bool
  bits : Syntax
  exc : Syntax
  only : Syntax
  deriving Inhabited

private def k (s : String) : SyntaxNodeKind := Name.mkStr `XBlue.BSV s
private def node (s : String) (args : Array Syntax) : Syntax := Syntax.node .none (k s) args
private def none' : Syntax := Syntax.node .none nullKind #[]
private def eId (n : Name) : Syntax := node "eId" #[mkIdent n]
private def eParen (e : Syntax) : Syntax := node "eParen" #[mkAtom "(", e, mkAtom ")"]
private def boolTy : Syntax := node "tName" #[mkIdent `Bool, none']

/-- `Decoupled#(T)` ↦ `(false, T)`, `Flipped#(Decoupled#(T))` ↦ `(true, T)`. -/
private partial def decoupledOf? (t : Syntax) : Option (Bool × Syntax) := do
  guard (t.getKind == k "tName" && t[1].getNumArgs > 0)
  let args := t[1][1].getSepArgs
  guard (args.size == 1)
  match t[0].getId with
  | `Decoupled => some (false, args[0]!)
  | `Flipped => do let (f, b) ← decoupledOf? args[0]!; guard (!f); some (true, b)
  | _ => none

/-- `p` with `_f` appended to its last component. -/
private def flat (p : Name) (f : Name) : Name := p.appendAfter ("_" ++ f.toString)

private def isField (f : Name) : Bool := f == `valid || f == `ready || f == `bits

/-- Whether the module drives field `f` of port `p`. -/
private def driven (p : Port) (f : Name) : Bool :=
  if p.flipped then f == `ready else f == `valid || f == `bits

structure St where
  ports : Std.HashMap Name Port := {}
  insts : Std.HashSet Name := {}
  /-- Driven fields of the module's own ports, as `p ++ f`. -/
  drives : Std.HashMap Name Syntax := {}

/-- One side of a `mkConnection`. -/
inductive End where
  | own (p : Port)
  | child (prefix_ : Name)

private def endOf (st : St) (i : Syntax) : Except String End := do
  let n := i.getId
  if let some p := st.ports[n]? then return .own p
  match n.components with
  | h :: _ :: _ => if st.insts.contains h then return .child n
  | _ => pure ()
  throw s!"{n} is neither a Decoupled port of this module nor a port of a child instance"

/-- The connections `mkConnection(src, dst)` makes: (side, field, side, field). -/
private def connections (src dst : End) : Array (End × Name × End × Name) :=
  #[(dst, `valid, src, `valid), (dst, `bits, src, `bits), (src, `ready, dst, `ready)]

mutual
/-- Reading field `f` of own port `p`: its input, or the expression driving it. -/
private partial def readOwn (st : St) (depth : Nat) (p : Port) (f : Name) : Except String Syntax := do
  if f == `fire then
    let r ← readOwn st depth p `ready
    let v ← readOwn st depth p `valid
    return eParen (node "eLAnd" #[r, mkAtom "&&", v])
  if driven p f then
    let some e := st.drives[p.name ++ f]? | throw s!"{p.name}.{f} is read but never driven"
    if depth > 64 then throw s!"{p.name}.{f} is driven by itself"
    return eParen (← rewrite st (depth + 1) e)
  return eId (flat p.name f)

/-- Rewrite the Decoupled reads inside a piece of syntax. -/
private partial def rewrite (st : St) (depth : Nat) (s : Syntax) : Except String Syntax := do
  if s.getKind == k "eId" && s[0].isIdent then
    let n := s[0].getId
    match n.components with
    | p :: f :: rest =>
      if let some port := st.ports[p]? then
        if f == `fire then
          unless rest.isEmpty do throw s!"{n}: `fire` has no fields"
          return ← readOwn st depth port f
        unless isField f do throw s!"{n}: a Decoupled port has fields valid, ready, bits and fire"
        -- an input reads as its flat port (a field of `bits` as its bundle's);
        -- a driven field as its expression
        if !driven port f then return eId (rest.foldl (· ++ ·) (flat p f))
        let e ← readOwn st depth port f
        return rest.foldl (fun e g => node "eDot" #[e, mkAtom ".", mkIdent g]) e
      if st.insts.contains p && n.components.length ≥ 3 && n.components.getLast! == `fire then
        let pre := n.components.dropLast.foldl (· ++ ·) .anonymous
        return eParen (node "eLAnd" #[eId (flat pre `ready), mkAtom "&&", eId (flat pre `valid)])
    | _ => pure ()
    return s
  match s with
  | .node info kind args => return .node info kind (← args.mapM (rewrite st depth))
  | _ => return s
end

/-- The declaration that drives field `f` of side `e` with expression `v`. -/
private def driveDecl (e : End) (f : Name) (v : Syntax) : Syntax :=
  match e with
  | .own p =>
    let (ty, exc, only) := if f == `bits then (p.bits, p.exc, p.only) else (boolTy, none', none')
    node "dMethod" #[mkAtom "method", ty, mkIdent (flat p.name f), mkAtom "=", v, none', exc, only,
      mkAtom ";"]
  | .child pre => node "dBind" #[mkIdent (flat pre f), mkAtom "=", v, mkAtom ";"]

private def readEnd (st : St) (e : End) (f : Name) : Except String Syntax :=
  match e with
  | .own p => readOwn st 0 p f
  | .child pre => pure (eId (flat pre f))

end Decoupled

open Decoupled in
/-- Expand a module's Decoupled declarations (`interface`, `p.f = e;`,
    `mkConnection`, and the `p.f` reads) into flat ports, outputs and bindings. -/
def expandDecoupled (decls : Array Syntax) : Elab.Command.CommandElabM (Array Syntax) := do
  let iface := k "dIface"
  let conn := k "dConnect"
  -- leave modules without Decoupled declarations untouched
  unless decls.any (fun d => d.getKind == iface || d.getKind == conn) do return decls
  let mut st : St := {}
  for d in decls do
    if d.getKind == k "dInst" then st := { st with insts := st.insts.insert d[1].getId }
    if d.getKind == iface then
      let some (flipped, bits) := decoupledOf? d[1]
        | throwErrorAt d[1] "an interface is `Decoupled#(T)` or `Flipped#(Decoupled#(T))`"
      let n := d[2].getId
      if st.ports.contains n then throwErrorAt d[2] "{n} is already declared"
      st := { st with ports := st.ports.insert n { name := n, flipped, bits, exc := d[3], only := d[4] } }
  let addDrive (st : St) (ref : Syntax) (p : Port) (f : Name) (e : Syntax) : Elab.Command.CommandElabM St := do
    unless isField f do throwErrorAt ref "{p.name}.{f}: a Decoupled port has fields valid, ready and bits"
    unless driven p f do throwErrorAt ref "{p.name}.{f} is an input of this module"
    if st.drives.contains (p.name ++ f) then throwErrorAt ref "{p.name}.{f} is already driven"
    return { st with drives := st.drives.insert (p.name ++ f) e }
  let lift {α} (ref : Syntax) (x : Except String α) : Elab.Command.CommandElabM α :=
    match x with
    | .ok a => pure a
    | .error e => throwErrorAt ref e
  -- the drives, from `p.f = e;` and from connections
  for d in decls do
    if d.getKind == k "dBind" then
      if let p :: f :: [] := d[0].getId.components then
        if let some port := st.ports[p]? then st ← addDrive st d port f d[2]
    if d.getKind == conn then
      let src ← lift d[2] (endOf st d[2])
      let dst ← lift d[4] (endOf st d[4])
      if let .own p := src then unless p.flipped do
        throwErrorAt d[2] "{p.name} is a producer port; a source here is a `Flipped` one"
      if let .own p := dst then if p.flipped then
        throwErrorAt d[4] "{p.name} is a consumer port; a sink here is a plain `Decoupled` one"
      for (e, f, from_, g) in connections src dst do
        if let .own p := e then
          let v := match from_ with
            | .own q => eId (q.name ++ g)
            | .child pre => eId (flat pre g)
          st ← addDrive st d p f v
  let mut out := #[]
  for d in decls do
    if d.getKind == iface then
      let p := st.ports[d[2].getId]!
      let input (f : Name) (ty exc only : Syntax) : Syntax :=
        node "dInput" #[mkAtom "input", ty, mkIdentFrom d[2] (flat p.name f), exc, only, mkAtom ";"]
      if p.flipped then
        out := out.push (input `valid boolTy none' none') |>.push (input `bits p.bits p.exc p.only)
      else
        out := out.push (input `ready boolTy none' none')
      continue
    if d.getKind == conn then
      let src ← lift d[2] (endOf st d[2])
      let dst ← lift d[4] (endOf st d[4])
      for (e, f, from_, g) in connections src dst do
        -- an own port's field: the drive recorded above, rewritten
        let v ← lift d <| match e with
          | .own p => rewrite st 0 st.drives[p.name ++ f]!
          | .child _ => readEnd st from_ g
        out := out.push (driveDecl e f v)
      continue
    if d.getKind == k "dBind" then
      if let p :: f :: [] := d[0].getId.components then
        if let some port := st.ports[p]? then
          out := out.push (driveDecl (.own port) f (← lift d (rewrite st 0 d[2])))
          continue
    out := out.push (← lift d (rewrite st 0 d))
  return out

end XBlue.BSV
