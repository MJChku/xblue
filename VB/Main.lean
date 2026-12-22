-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import VB.Elab
import VB.Flatten
import VB.Sim
import VB.Emit
import VB.Lean
import VB.Proof.WfCheck
import VB.RoundTrip

/-!
# `lake exe vb`: the VB command line

* `vb elab FILE…` — parse, and elaborate every module as a top
* `vb sim --top T [--cycles N] [--seed S] --out DIR FILE…` — flatten `T`,
  simulate it on random inputs from the all-zero state, and write
  `DIR/ports.json`, `DIR/stim.txt` (inputs per cycle) and `DIR/vb.txt`
  (outputs per cycle), for comparison with Verilator (`VB/tools/cosim.py`)
* `vb emit [--top T] [--flat] --out FILE FILE…` — emit SystemVerilog
* `vb roundtrip [--trials K] FILE…` — emit every module, read the text back,
  and compare each module with its reading on random states and inputs
  (instances replaced by the same random functions on both sides)
* `vb flatcheck --top T [--cycles N] FILE…` — co-simulate the hierarchical
  semantics `Design.den` against the flattened module
-/

open VB VB.Elab

def readSources (paths : List String) : IO (List VB.Parse.SModule) := do
  let files ← paths.mapM fun (p : String) => return (p, ← IO.FS.readFile (System.FilePath.mk p))
  match parseSources files with
  | .ok ms => return ms
  | .error e => throw (IO.userError e)

def orThrow {α : Type} : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError e)

structure Opts where
  top : Option String := none
  cycles : Nat := 10000
  seed : Nat := 1
  out : String := ""
  flat : Bool := false
  trials : Nat := 20
  depth : Nat := 64
  ns : String := "VB.Source"
  check : Bool := false
  files : List String := []

partial def parseOpts : List String → Opts → Opts
  | "--top" :: t :: r, o => parseOpts r { o with top := some t }
  | "--cycles" :: n :: r, o => parseOpts r { o with cycles := n.toNat! }
  | "--seed" :: n :: r, o => parseOpts r { o with seed := n.toNat! }
  | "--out" :: f :: r, o => parseOpts r { o with out := f }
  | "--trials" :: n :: r, o => parseOpts r { o with trials := n.toNat! }
  | "--check" :: r, o => parseOpts r { o with check := true }
  | "--ns" :: n :: r, o => parseOpts r { o with ns := n }
  | "--depth" :: n :: r, o => parseOpts r { o with depth := n.toNat! }
  | "--flat" :: r, o => parseOpts r { o with flat := true }
  | f :: r, o => parseOpts r { o with files := o.files ++ [f] }
  | [], o => o

def cmdElab (paths : List String) : IO UInt32 := do
  let ms ← readSources paths
  let mut ok := 0
  let mut bad := 0
  let mut notes := 0
  let mut items := 0
  let mut regs := 0
  let mut mems := 0
  for m in ms do
    if !m.params.isEmpty then continue
    match elabDesign ms [m.name] with
    | .ok d =>
        ok := ok + 1
        let top := (d.find? m.name).get!
        notes := notes + top.notes.size
        items := items + top.comb.size + top.seq.size
        regs := regs + (top.vars.filter (·.isState)).size
        mems := mems + top.mems.size
    | .error e =>
        bad := bad + 1
        IO.eprintln s!"FAIL {m.name}: {e}"
  IO.println s!"parsed {ms.length} modules; elaborated {ok} as tops, failed {bad}; \
    {items} items, {regs} registers, {mems} memories, {notes} notes"
  return if bad == 0 then 0 else 1

def loadTop (o : Opts) : IO (Design × Module) := do
  let ms ← readSources o.files
  let some t := o.top | throw (IO.userError "--top required")
  let d ← orThrow (elabDesign ms [t])
  return (d, (d.find? t).get!)

/-! ## Random stimulus -/

inductive PortKind where
  | clock | reset | resetN | data
  deriving BEq

def portKind (n : String) : PortKind :=
  let l := n.toLower
  if l == "clock" || l == "clk" || l.endsWith "_clk" || l.endsWith "_clock" then .clock
  else if n == "RST_N" || l.endsWith "rst_n" then .resetN
  else if l == "reset" || l == "rst" || l.endsWith "_reset" then .reset
  else .data

def kindStr : PortKind → String
  | .clock => "clock" | .reset => "reset" | .resetN => "resetn" | .data => "data"

/-- Inputs for one cycle: clocks 0, resets asserted for the first 4 cycles
    and then with probability 1/64, data uniform. -/
def randInputs (m : Module) (cyc : Nat) (g : Rng) : Array Val × Rng := Id.run do
  let mut g := g
  let mut out := #[]
  for x in m.inputs do
    let d := m.vars.getD x default
    let (r, g') := g.bits d.width
    g := g'
    let assert := cyc < 4 || r % 64 == 0
    let v := match portKind d.name with
      | .clock => 0
      | .reset => if assert then 1 else 0
      | .resetN => if assert then 0 else 1
      | .data => r
    out := out.push ⟨d.width, BitVec.ofNat d.width v⟩
  return (out, g)

def jsonPorts (m : Module) : String :=
  let one (x : Nat) : String :=
    let d := m.vars.getD x default
    s!"\{\"name\": \"{d.name}\", \"width\": {d.width}, \"kind\": \"{kindStr (portKind d.name)}\"}"
  "{\"inputs\": [" ++ ", ".intercalate (m.inputs.toList.map one) ++ "],\n \"outputs\": [" ++
    ", ".intercalate (m.outputs.toList.map one) ++ "]}\n"

def hexLine (vs : Array Val) : String := " ".intercalate (vs.toList.map fun v => hexOf v.bv.toNat)

def cmdSim (o : Opts) : IO UInt32 := do
  let (d, top) ← loadTop o
  let t0 ← IO.monoMsNow
  let m ← orThrow (flatten d 64 top)
  let t1 ← IO.monoMsNow
  IO.FS.createDirAll o.out
  IO.FS.writeFile s!"{o.out}/ports.json" (jsonPorts m)
  let stim ← IO.FS.Handle.mk s!"{o.out}/stim.txt" .write
  let tr ← IO.FS.Handle.mk s!"{o.out}/vb.txt" .write
  let mut s := m.zeroState
  let mut g : Rng := ⟨o.seed.toUInt64⟩
  for c in [0:o.cycles] do
    let (i, g') := randInputs m c g
    g := g'
    let (out, s') := m.step s i
    s := s'
    stim.putStrLn (hexLine i)
    tr.putStrLn (hexLine out)
  stim.flush; tr.flush
  let t2 ← IO.monoMsNow
  let nregs := (m.vars.filter (·.isState)).size
  IO.println s!"{m.name}: {m.vars.size} vars ({nregs} registers), {m.mems.size} memories, \
    {m.comb.size} comb items, {m.seq.size} clocked blocks; flatten {t1 - t0} ms; \
    {o.cycles} cycles in {t2 - t1} ms"
  return 0

def cmdEmit (o : Opts) : IO UInt32 := do
  let ms ← readSources o.files
  let tops := match o.top with | some t => [t] | none => (ms.filter (·.params.isEmpty)).map (·.name)
  let d ← orThrow (elabDesign ms tops)
  let txt ← if o.flat then
      let m ← orThrow (flatten d 64 ((d.find? tops.head!).get!))
      pure (m.toSV fun _ => (#[], #[]))
    else pure d.toSV
  IO.FS.writeFile o.out txt
  IO.println s!"emitted {if o.flat then 1 else d.mods.size} module(s) to {o.out}"
  return 0

/-! ## Round trip -/

def cmdRoundtrip (o : Opts) : IO UInt32 := do
  let ms ← readSources o.files
  let tops := (ms.filter (·.params.isEmpty)).map (·.name)
  let d ← orThrow (elabDesign ms tops)
  let txt := d.toSV
  let ms' ← orThrow (parseSources [("<emitted>", txt)])
  let d' ← orThrow (elabDesign ms' (d.mods.toList.map (·.name)))
  let mut bad := 0
  let mut checked := 0
  let mut g : Rng := ⟨o.seed.toUInt64⟩
  for m in d.mods do
    let m' ← match d'.find? m.name with
      | some m' => pure m'
      | none => throw (IO.userError s!"{m.name}: missing after round trip")
    let sig (n : Module) := (n.inputs.map fun x => (n.vars.getD x default).name,
      n.outputs.map fun x => (n.vars.getD x default).name,
      (n.inputs ++ n.outputs).map fun x => (n.vars.getD x default).width)
    if sig m != sig m' || stateNames m != stateNames m' || m.mems != m'.mems ||
       m.insts.map (·.module) != m'.insts.map (·.module) then
      IO.eprintln s!"{m.name}: interface, registers, memories or instances differ"
      bad := bad + 1
      continue
    let mut ok := true
    for t in [0:o.trials] do
      let (s, g1) := randState m g
      let (i, g2) := randInputs m 100 g1
      g := g2
      let seed := (t * 7919 + 17).toUInt64
      let (o1, n1) := stepWith m (oracle d m seed) s i
      let (o2, n2) := stepWith m' (oracle d' m' seed) (transport m m' s) i
      if o1 != o2 || transport m m' n1 != n2 then
        ok := false
        let diff := (List.range o1.size).filter (fun j => o1[j]? != o2[j]?) |>.map
          fun j => (m.vars.getD (m.outputs.getD j 0) default).name
        IO.eprintln s!"{m.name}: trial {t} differs (outputs {diff.take 5})"
        break
    checked := checked + 1
    if !ok then bad := bad + 1
  IO.println s!"round trip: {checked} modules compared on {o.trials} random states/inputs each \
    ({txt.length} bytes of SV); {bad} mismatches"
  if o.out != "" then IO.FS.writeFile o.out txt
  return if bad == 0 then 0 else 1

/-- Zero state of an instance slot of the hierarchical semantics. -/
def kidZero (d : Design) (n : Nat) (zs : (m : Module) → (d.den n m).S) :
    (o : Option Module) → (match o with | some c => d.den n c | none => Mealy.const #[]).S
  | some c => zs c
  | none => ()

/-- Zero state of the hierarchical semantics. -/
def VB.Design.zeroS (d : Design) : (n : Nat) → (m : Module) → (d.den n m).S
  | 0, m => m.zeroState
  | n + 1, m => (m.zeroState, fun k => kidZero d n (d.zeroS n) (d.find? (m.insts[k]).module))

def cmdFlatcheck (o : Opts) : IO UInt32 := do
  let (d, top) ← loadTop o
  let fuel := 64
  let mf ← orThrow (flatten d fuel top)
  let M := d.den fuel top
  let mut s := d.zeroS fuel top
  let mut sf := mf.zeroState
  let mut g : Rng := ⟨o.seed.toUInt64⟩
  for c in [0:o.cycles] do
    let (i, g') := randInputs top c g
    g := g'
    let o1 := M.out s i
    let (o2, sf') := mf.step sf i
    if o1 != o2 then
      IO.eprintln s!"{top.name}: hierarchical and flattened outputs differ at cycle {c}"
      return 1
    s := M.next s i
    sf := sf'
  IO.println s!"{top.name}: hierarchical = flattened for {o.cycles} cycles"
  return 0

/-- `vb wfcheck [--top T] FILE…`: run `Design.wfCheck` on every (or one) top. -/
def cmdWfcheck (o : Opts) : IO UInt32 := do
  let ms ← readSources o.files
  let mut pass := 0
  let mut fail := 0
  let mut other := 0
  let mut why : Std.HashMap String Nat := {}
  for m in ms do
    if !m.params.isEmpty then continue
    if let some t := o.top then if m.name != t then continue
    match elabDesign ms [m.name] with
    | .error _ => other := other + 1
    | .ok d =>
        let top := (d.find? m.name).get!
        if d.wfCheck o.depth top then pass := pass + 1
        else
          fail := fail + 1
          let rs := d.wfReasons o.depth top
          IO.println s!"FAIL {m.name}: {rs.take 3}"
          for r in rs do
            -- count the reason with instance path stripped
            let key := (r.splitOn ": ").getLast!
            why := why.insert key (why.getD key 0 + 1)
  IO.println s!"wfcheck: {pass} pass, {fail} fail, {other} did not elaborate"
  for (k, v) in why.toList do IO.println s!"  {v} x {k}"
  return if fail == 0 then 0 else 1

/-- `vb lean --top T [--ns NS] [--out F] FILE…`: print the elaborated design of `T`
    as a Lean file (`def source : VB.Module`, `def design : VB.Design`).
    With `--check`, compare against the existing `--out` file instead of writing. -/
def cmdLean (o : Opts) : IO UInt32 := do
  let (d, _) ← loadTop o
  let txt := VB.Lean.designFile o.ns d o.top.get! o.files
  if o.check then
    -- `--check --out F`: the literal in `F` is exactly the elaborator's output
    let old ← IO.FS.readFile (System.FilePath.mk o.out)
    if old == txt then
      IO.println s!"{o.out}: literal matches the elaborated design"
      return 0
    IO.eprintln s!"{o.out}: literal differs from the elaborated design"
    return 1
  if o.out == "" then IO.print txt else IO.FS.writeFile o.out txt
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | "elab" :: paths => cmdElab paths
  | "sim" :: r => cmdSim (parseOpts r {})
  | "emit" :: r => cmdEmit (parseOpts r {})
  | "roundtrip" :: r => cmdRoundtrip (parseOpts r {})
  | "flatcheck" :: r => cmdFlatcheck (parseOpts r {})
  | "lean" :: r => cmdLean (parseOpts r {})
  | "wfcheck" :: r => cmdWfcheck (parseOpts r {})
  | _ =>
    IO.eprintln "usage: vb (elab | sim | emit | roundtrip | flatcheck) …  (see VB/Main.lean)"
    return 2
