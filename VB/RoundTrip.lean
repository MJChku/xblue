-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import VB.Elab
import VB.Sim
import VB.Emit

/-!
# Round trip: print, read back, compare

`Design.roundTripText d txt`: `txt` (the SV printed from `d`) is parsed and
elaborated again, and every module of `d` is compared with its reading: the
interface (port names and widths), registers, memories and instances, then
random states and inputs (instances replaced by the same random functions on
both sides). The parser is partial, so this is a check, not a proof. Used by
`vb roundtrip` and by `XBlue.Emit.emit`.
-/

namespace VB
open VB.Elab

def mix (h x : UInt64) : UInt64 := (Rng.next ⟨h ^^^ (x * 0x9E3779B97F4A7C15)⟩).1

/-- A deterministic pseudo-random function standing for instance `k` of
    child `c`: its outputs depend on all of its inputs. -/
def oracle (d : Design) (m : Module) (seed : UInt64) (k : Nat) (ins : Array Val) : Array Val :=
  match m.insts[k]? >>= fun i => d.find? i.module with
  | none => #[]
  | some c => Id.run do
    -- each output depends only on the inputs `outDeps` lists, as the real child would
    let mut out := #[]
    for h : j in [0:c.outputs.size] do
      let deps := c.outDeps.getD j #[]
      let mut acc := mix seed (k.toUInt64 * 1000003 + j.toUInt64)
      for i in deps do
        let v := ins.getD i default
        acc := mix acc (v.bv.toNat % 2 ^ 64).toUInt64
        acc := mix acc (v.bv.toNat >>> 64).toUInt64
      let w := (c.vars.getD c.outputs[j] default).width
      out := out.push ⟨w, BitVec.ofNat w ((Rng.bits ⟨acc⟩ w).1)⟩
    return out

def stepWith (m : Module) (kout : Nat → Array Val → Array Val) (s : FState) (i : Array Val) :
    Array Val × FState :=
  let ρ := m.cycleEnv kout s i
  (m.readOuts ρ, m.nextF ρ s)

def randState (m : Module) (g : Rng) : FState × Rng := Id.run do
  let mut g := g
  let mut regs := #[]
  for d in m.vars do
    if d.isState then
      let (r, g') := g.bits d.width
      g := g'
      regs := regs.push ⟨d.width, BitVec.ofNat d.width r⟩
    else regs := regs.push (Val.zero d.width)
  let mut mems := #[]
  for k in m.mems do
    let mut a := #[]
    for _ in [0:k.depth] do
      let (r, g') := g.bits k.width
      g := g'
      a := a.push ⟨k.width, BitVec.ofNat k.width r⟩
    mems := mems.push a
  return (⟨regs, mems⟩, g)

/-- Move a state of `m` to `m'` by register and memory names. -/
def transport (m m' : Module) (s : FState) : FState :=
  let idx : Std.HashMap String Nat := (m.vars.mapIdx fun i d => (d.name, i)).foldl
    (fun h (n, i) => h.insert n i) {}
  let midx : Std.HashMap String Nat := (m.mems.mapIdx fun i d => (d.name, i)).foldl
    (fun h (n, i) => h.insert n i) {}
  { regs := m'.vars.map fun d =>
      if d.isState then ((idx[d.name]?).map (s.regs.getD · (Val.zero d.width))).getD (Val.zero d.width)
      else Val.zero d.width
    mems := m'.mems.map fun d => ((midx[d.name]?).map (s.mems.getD · #[])).getD #[] }

def stateNames (m : Module) : List (String × Nat) :=
  (m.vars.filter (·.isState)).toList.map fun d => (d.name, d.width)


/-- Uniform random inputs (clocks included). -/
def randIns (m : Module) (g : Rng) : Array Val × Rng := Id.run do
  let mut g := g
  let mut out := #[]
  for x in m.inputs do
    let w := (m.vars.getD x default).width
    let (r, g') := g.bits w
    g := g'
    out := out.push ⟨w, BitVec.ofNat w r⟩
  return (out, g)

/-- Compare `d` with the reading of `txt`; `none` when they agree. -/
def Design.roundTripText (d : Design) (txt : String) (trials seed : Nat := 20) : Option String :=
  match parseSources [("<emitted>", txt)] with
  | .error e => some s!"emitted SV does not parse: {e}"
  | .ok ms' =>
    match elabDesign ms' (d.mods.toList.map (·.name)) with
    | .error e => some s!"emitted SV does not elaborate: {e}"
    | .ok d' => Id.run do
      let mut g : Rng := ⟨seed.toUInt64⟩
      for m in d.mods do
        let some m' := d'.find? m.name | return some s!"{m.name}: missing after round trip"
        let sig (n : Module) := (n.inputs.map fun x => (n.vars.getD x default).name,
          n.outputs.map fun x => (n.vars.getD x default).name,
          (n.inputs ++ n.outputs).map fun x => (n.vars.getD x default).width)
        if sig m != sig m' || stateNames m != stateNames m' || m.mems != m'.mems ||
           m.insts.map (·.module) != m'.insts.map (·.module) then
          return some s!"{m.name}: interface, registers, memories or instances differ after round trip"
        for t in [0:trials] do
          let (s, g1) := randState m g
          let (i, g2) := randIns m g1
          g := g2
          let sd := (t * 7919 + 17).toUInt64
          let (o1, n1) := stepWith m (oracle d m sd) s i
          let (o2, n2) := stepWith m' (oracle d' m' sd) (transport m m' s) i
          if o1 != o2 || transport m m' n1 != n2 then
            return some s!"{m.name}: round trip differs on trial {t}"
      return none

end VB
