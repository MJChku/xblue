-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import XBlue.Lower
import VB.Opt

/-!
# Readable names for the emitted wires

The lowering numbers its temporaries `_t<k>` (one per bind of the compiled
block) and the emitter's hoisting names shared nodes `_s<k>`. This file derives
names from the schedule: the guard of rule `r` is `r_fire`, the write of register
`x` by `r` is `x_after_r`, the signals of an array write port are `a_r_wen`,
`a_r_widx`, `a_r_wdata`, `a_r_wmask`. A wire that is only a copy of another one
passes its name on to it.

Nothing here is trusted: names are not part of a `VB` module's meaning
(`VB.renameWires_equiv`), uniqueness is made by construction and checked again by
`Lower.wellNamed` at emit time, and a wrong guess only gives a misleading name.
-/

namespace XBlue
namespace Emit

open VB

variable {S : Sig}

def dstName {w : Nat} (d : Design S) : Dst S w → String
  | .reg m => d.regNames.get m
  | .wire m => d.wireNames.get m

/-- The binds of the compiled schedule, in the order `compile` creates them. -/
def bindHints (d : Design S) : Sched S → List String
  | .skip => []
  | .rule n a =>
      (n ++ "_fire") :: (a.writes.map fun wr => dstName d wr.dst ++ "_after_" ++ n) ++
      a.arrayWrites.flatMap fun wr =>
        let an := d.arrNames.get wr.dst
        [an ++ "_" ++ n ++ "_wen", an ++ "_" ++ n ++ "_widx", an ++ "_" ++ n ++ "_wdata",
         an ++ "_" ++ n ++ "_wmask"]
  | .seq a b => bindHints d a ++ bindHints d b
  | .par a b => bindHints d a ++ bindHints d b

/-- A hint as an identifier: other characters (a submodule's `.`) become `_`. -/
def ident (s : String) : String :=
  String.ofList (s.toList.map fun c => if c.isAlphanum || c == '_' then c else '_')

/-- `_t<k>` or `_s<k>`: a name the toolchain made up. -/
def madeUp (n : String) : Bool :=
  match n.toList with
  | '_' :: c :: rest => (c == 't' || c == 's') && !rest.isEmpty && rest.all Char.isDigit
  | _ => false

def tempIndex (n : String) : Option Nat :=
  match n.toList with
  | '_' :: 't' :: rest => if rest.isEmpty then none else (String.ofList rest).toNat?
  | _ => none

/-- The wire names the schedule suggests, by variable: the bind hints, passed on through
    copies, and `<reg>_next` for the wire a register loads. -/
def hintTable (hints : Array String) (core0 : Module) : Std.HashMap VarId String :=
  let h0 : Std.HashMap VarId String := Id.run do
    let mut h : Std.HashMap VarId String := {}
    for hx : x in [0:core0.vars.size] do
      if let some k := tempIndex (core0.vars[x]!).name then
        if let some s := hints[k]? then h := h.insert x s
    return h
  -- a copy `x = y` gives `y` the name of `x` when `y` has none
  let h1 := (List.range 3).foldl (fun h _ =>
    core0.comb.foldl (fun h it =>
      match it with
      | .assign (.var x _ _) (.var y _) =>
          match h[x]? with
          | some s => if h.contains y then h else h.insert y s
          | none => h
      | _ => h) h) h0
  -- the wire a register loads
  let rec nexts : Stmt → List (VarId × VarId)
    | .skip => []
    | .seq a b => nexts a ++ nexts b
    | .ite _ t e => nexts t ++ nexts e
    | .assign true (.var r _ _) (.var x _) => [(r, x)]
    | .assign .. => []
  core0.seq.foldl (fun h b =>
    (nexts b.body).foldl (fun h (r, x) =>
      if madeUp (core0.vars[x]!).name && !(core0.vars[r]!).name.isEmpty then
        h.insert x ((core0.vars[r]!).name ++ "_next")
      else h) h) h1

/-- Wires that stay named after what they decide: rule guards. -/
def keepWire (tbl : Std.HashMap VarId String) (x : VarId) : Bool :=
  match tbl[x]? with
  | some s => s.endsWith "_fire"
  | none => false

/-- Names for the made-up wires of `m` that something still mentions (`m` is a
    simplification of `core0`, which has the same variables): the hints, made unique. -/
def optNames (tbl : Std.HashMap VarId String) (m : Module) : Std.HashMap VarId String :=
  let mentioned : Std.HashSet VarId :=
    m.seq.foldl (fun s b => (b.body.reads ++ b.body.writes).foldl (·.insert ·) s)
      (m.comb.foldl (fun s it => (it.rd ++ it.writes).foldl (·.insert ·) s) {})
  let used0 : Std.HashSet String :=
    (m.vars.toList.filter (fun d => !madeUp d.name)).foldl (fun s d => s.insert d.name)
      (m.mems.toList.foldl (fun s d => s.insert d.name) {})
  -- a name for a wire without a hint, from its definition
  let defs : Std.HashMap VarId AnyExpr := m.comb.foldl (fun h it =>
    match it with
    | .assign (.var x _ _) (w := w) e => h.insert x ⟨w, e⟩
    | _ => h) {}
  let out : Std.HashMap VarId String := Id.run do
    let mut used := used0
    let mut t : Std.HashMap VarId String := {}
    let pick (base : String) (used : Std.HashSet String) : String := Id.run do
      let mut cand := base
      let mut k := 2
      while used.contains cand do
        cand := base ++ "_" ++ toString k
        k := k + 1
      return cand
    -- first the names the schedule suggests
    for hx : x in [0:m.vars.size] do
      if madeUp (m.vars[x]).name && mentioned.contains x then
        if let some base := tbl[x]? then
          let cand := pick (ident base) used
          used := used.insert cand
          t := t.insert x cand
    -- then the others, from their definitions and the names they read (only names that are
    -- not themselves made up from definitions, so that names do not grow)
    let th := t
    let real (v : VarId) : Option String :=
      if madeUp (m.vars[v]!).name then th[v]? else some (m.vars[v]!).name
    for hx : x in [0:m.vars.size] do
      if madeUp (m.vars[x]).name && mentioned.contains x && !t.contains x then
        let base :=
          match defs[x]? with
          | some ⟨_, .extract lo n (.var v _)⟩ =>
              match real v with
              | some r =>
                  if n == 1 then r ++ "_" ++ toString lo
                  else r ++ "_" ++ toString (lo + n - 1) ++ "_" ++ toString lo
              | none => "w"
          | some a =>
              let suffix := match a.e with | .mux .. => "_sel" | _ => "_w"
              match (a.e.reads.filterMap real).head? with
              | some n => n ++ suffix
              | none => "w"
          | none => "w"
        let cand := pick base used
        used := used.insert cand
        t := t.insert x cand
    return t
  out

end Emit
end XBlue
