-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import VB.Syntax
import VB.Mealy

/-!
# VB: denotational semantics

A module denotes a synchronous Mealy machine (`VB.Mealy`):

* its state is the value of every register and every memory word, plus the
  states of its instances;
* `out s i` evaluates the combinational items (`Module.comb`) in order,
  starting from an environment in which inputs have their values, registers
  their state values and every other variable 0, and reads the outputs;
* `next s i` runs every clocked block on that environment: reads see the
  environment, blocking writes update a block-local copy, nonblocking writes
  accumulate into the next state (later writes win, bit by bit), and memory
  reads see the memories at the start of the cycle.

Every function here is total and executable: the simulator (`VB.Sim`) runs
exactly these functions.
-/

namespace VB

/-- A value of some width. -/
structure Val where
  w : Nat
  bv : BitVec w
  deriving DecidableEq

instance : Inhabited Val := ⟨⟨0, 0#0⟩⟩
instance : Repr Val := ⟨fun v _ => s!"{v.w}'h{String.ofList (Nat.toDigits 16 v.bv.toNat)}"⟩

def Val.zero (w : Nat) : Val := ⟨w, 0#w⟩

/-- The value at width `w` (zero-extended or truncated if the widths differ). -/
def Val.get (v : Val) (w : Nat) : BitVec w :=
  if h : v.w = w then h ▸ v.bv else v.bv.setWidth w

/-- Variable values, indexed by `VarId`. -/
abbrev Env := Array Val
/-- Memory contents, indexed by `MemId` then word address. -/
abbrev Mems := Array (Array Val)

/-! ## Expressions -/

def Expr.eval (ρ : Env) (μ : Mems) : {w : Nat} → Expr w → BitVec w
  | _, .const v => v
  | w, .var x _ => (ρ.getD x (Val.zero w)).get w
  | w, .mem m _ a => ((μ.getD m #[]).getD (a.eval ρ μ).toNat (Val.zero w)).get w
  | _, .un op e => op.eval (e.eval ρ μ)
  | _, .bin op a b => op.eval (a.eval ρ μ) (b.eval ρ μ)
  | _, .cmp op a b => op.eval (a.eval ρ μ) (b.eval ρ μ)
  | _, .red op e => op.eval (e.eval ρ μ)
  | _, .shift op e n => op.eval (e.eval ρ μ) (n.eval ρ μ).toNat
  | _, .mux c t e => if (c.eval ρ μ).getLsbD 0 then t.eval ρ μ else e.eval ρ μ
  | _, .concat a b => a.eval ρ μ ++ b.eval ρ μ
  | _, .repl n e => BitVec.replicate n (e.eval ρ μ)
  | _, .zext v e => (e.eval ρ μ).setWidth v
  | _, .sext v e => (e.eval ρ μ).signExtend v
  | _, .extract lo v e => (e.eval ρ μ).extractLsb' lo v
  | _, .dynExtract v e o => (e.eval ρ μ).extractLsb' (o.eval ρ μ).toNat v

/-! ## Assignment -/

/-- `old` with bits `[lo, lo+v)` replaced by `x` (bits past `old` dropped). -/
def insertBits {W v : Nat} (old : BitVec W) (lo : Nat) (x : BitVec v) : BitVec W :=
  let mask : BitVec W := (BitVec.allOnes v).setWidth W <<< lo
  (old &&& ~~~mask) ||| (x.setWidth W <<< lo)

/-- Replace bits `[lo, lo+v)` of a value, keeping its width. -/
def Val.insert {v : Nat} (old : Val) (lo : Nat) (x : BitVec v) : Val :=
  if h : lo = 0 ∧ v = old.w then ⟨old.w, h.2 ▸ x⟩ else ⟨old.w, insertBits old.bv lo x⟩

/-- A resolved assignment target: run-time offsets and addresses evaluated. -/
inductive Loc where
  | var (i lo v : Nat)
  | mem (m a lo v : Nat)

/-- Resolve a target's index expressions in `(ρ, μ)`. -/
def LVal.loc (ρ : Env) (μ : Mems) : LVal → Loc
  | .var i lo v => .var i lo v
  | .dyn i v o => .var i (o.eval ρ μ).toNat v
  | .mem m a lo v => .mem m (a.eval ρ μ).toNat lo v

/-- Write `x` to a variable location (memory locations are not written). -/
def Loc.writeEnv {w : Nat} (x : BitVec w) : Loc → Env → Env
  | .var i lo v, ρ => ρ.modify i (·.insert lo (x.setWidth v))
  | .mem .., ρ => ρ

/-- Write `x` to a location; out-of-range words are dropped. -/
def Loc.write {w : Nat} (x : BitVec w) : Loc → Env × Mems → Env × Mems
  | .var i lo v, (ρ, μ) => (ρ.modify i (·.insert lo (x.setWidth v)), μ)
  | .mem m a lo v, (ρ, μ) => (ρ, μ.modify m (·.modify a (·.insert lo (x.setWidth v))))

/-- Big-step execution of a statement. `cur` is the environment that reads
    see and blocking writes update; `pend` accumulates nonblocking writes;
    memories are read from `μ`. Blocking writes to memories are not in the
    subset (the elaborator rejects them); here they are dropped. -/
def Stmt.exec (μ : Mems) : Stmt → Env → Env × Mems → Env × (Env × Mems)
  | .skip, cur, pend => (cur, pend)
  | .seq a b, cur, pend =>
      let r := a.exec μ cur pend
      b.exec μ r.1 r.2
  | .ite c t e, cur, pend =>
      if (c.eval cur μ).getLsbD 0 then t.exec μ cur pend else e.exec μ cur pend
  | .assign false lv e, cur, pend =>
      let l := lv.loc cur μ
      let x := e.eval cur μ
      (l.writeEnv x cur, pend)
  | .assign true lv e, cur, pend =>
      let l := lv.loc cur μ
      let x := e.eval cur μ
      (cur, l.write x pend)

/-! ## Modules -/

/-- A machine whose inputs and outputs are port values, by port position. -/
abbrev Machine := Mealy (Array Val) (Array Val)

/-- The flat part of a module's state: register values (indexed like
    `Module.vars`; non-registers hold 0) and memories. -/
structure FState where
  regs : Env
  mems : Mems
  deriving DecidableEq, Inhabited

/-- Registers from the state, every other variable 0. -/
def Module.startBase (m : Module) (s : FState) : Env :=
  m.vars.mapIdx fun i d =>
    if d.isState then ⟨d.width, (s.regs.getD i (Val.zero d.width)).get d.width⟩ else Val.zero d.width

/-- Set input port `j` of the environment from the inputs `inp`. -/
def Module.startStep (m : Module) (inp : Array Val) (ρ : Env) (j : Nat) : Env :=
  let x := m.inputs[j]!
  let w := (m.vars.getD x default).width
  ρ.set! x ⟨w, (inp.getD j (Val.zero w)).get w⟩

/-- The environment a cycle starts from: inputs from `inp` (by port
    position), registers from the state, everything else 0. -/
def Module.start (m : Module) (s : FState) (inp : Array Val) : Env :=
  (List.range m.inputs.size).foldl (m.startStep inp) (m.startBase s)

/-- The values of instance `k`'s input ports. -/
def Module.kidIns (m : Module) (ρ : Env) (μ : Mems) (k : Nat) : Array Val :=
  match m.insts[k]? with
  | some inst => inst.ins.map fun a => ⟨a.w, a.e.eval ρ μ⟩
  | none => #[]

/-- One combinational item. `kout k i` is instance `k`'s output function at
    its current state. -/
def Module.combStep (m : Module) (μ : Mems) (kout : Nat → Array Val → Array Val) (ρ : Env) :
    CombItem → Env
  | .assign lv e =>
      let l := lv.loc ρ μ
      let x := e.eval ρ μ
      l.writeEnv x ρ
  | .proc ws body =>
      let ρ0 := ws.foldl (fun ρ x => ρ.modify x fun v => Val.zero v.w) ρ
      (body.exec μ ρ0 (#[], μ)).1
  | .instOut k j lv =>
      let v := (kout k (m.kidIns ρ μ k)).getD j default
      let l := lv.loc ρ μ
      l.writeEnv (v.get lv.width) ρ

/-- All combinational items, in order. -/
def Module.evalComb (m : Module) (μ : Mems) (kout : Nat → Array Val → Array Val) (ρ : Env) : Env :=
  m.comb.foldl (m.combStep μ kout) ρ

def Module.readOuts (m : Module) (ρ : Env) : Array Val :=
  m.outputs.map fun x => ρ.getD x default

/-- Keep the registers of an environment (zero elsewhere). -/
def Module.restrict (m : Module) (ρ : Env) : Env :=
  m.vars.mapIdx fun i d =>
    if d.isState then ⟨d.width, (ρ.getD i (Val.zero d.width)).get d.width⟩ else Val.zero d.width

/-- The clocked blocks, in order, from the cycle's environment `ρ`. -/
def Module.seqNext (m : Module) (ρ : Env) (μ : Mems) : Env × Mems :=
  m.seq.foldl (fun pend b => (b.body.exec μ ρ pend).2) (ρ, μ)

/-- A state of the right shape whose initialized registers hold their
    initial values. -/
def Module.okState (m : Module) (s : FState) : Bool :=
  s.regs.size == m.vars.size &&
  (List.range m.vars.size).all (fun i =>
    let d := m.vars.getD i default
    let v := s.regs.getD i default
    v.w == d.width && (d.isState || v.bv == 0#v.w) &&
      (match d.init with | some n => d.isState → v.bv.toNat == n % 2 ^ d.width | none => true)) &&
  s.mems.size == m.mems.size &&
  (List.range m.mems.size).all (fun k =>
    let d := m.mems.getD k default
    let a := s.mems.getD k #[]
    a.size == d.depth && a.all (·.w == d.width))

/-- The all-zero state (initialized registers at their initial values). -/
def Module.zeroState (m : Module) : FState where
  regs := m.vars.map fun d => if d.isState then ⟨d.width, BitVec.ofNat d.width (d.init.getD 0)⟩
    else Val.zero d.width
  mems := m.mems.map fun d => Array.replicate d.depth (Val.zero d.width)

/-- The environment at the end of the combinational part of a cycle. -/
def Module.cycleEnv (m : Module) (kout : Nat → Array Val → Array Val) (s : FState)
    (i : Array Val) : Env :=
  m.evalComb s.mems kout (m.start s i)

/-- The flat part of the next state. -/
def Module.nextF (m : Module) (ρ : Env) (s : FState) : FState :=
  let r := m.seqNext ρ s.mems
  ⟨m.restrict r.1, r.2⟩

/-- Instance output functions at the instances' current states. -/
def Module.koutOf (m : Module) (kid : Fin m.insts.size → Machine)
    (ks : (k : Fin m.insts.size) → (kid k).S) : Nat → Array Val → Array Val :=
  fun k x => if h : k < m.insts.size then (kid ⟨k, h⟩).out (ks ⟨k, h⟩) x else #[]

/-- A module with its instances given as Mealy machines. -/
def Module.den (m : Module) (kid : Fin m.insts.size → Machine) : Machine where
  S := FState × ((k : Fin m.insts.size) → (kid k).S)
  init s := m.okState s.1 = true ∧ ∀ k, (kid k).init (s.2 k)
  out s i := m.readOuts (m.cycleEnv (m.koutOf kid s.2) s.1 i)
  next s i :=
    let ρ := m.cycleEnv (m.koutOf kid s.2) s.1 i
    (m.nextF ρ s.1, fun k => (kid k).next (s.2 k) (m.kidIns ρ s.1.mems k))

/-- A module without instances, as a Mealy machine on `FState` (instance
    outputs, if any, read as empty). -/
def Module.flatDen (m : Module) : Machine where
  S := FState
  init s := m.okState s = true
  out s i := m.readOuts (m.cycleEnv (fun _ _ => #[]) s i)
  next s i := m.nextF (m.cycleEnv (fun _ _ => #[]) s i) s

/-- A design's hierarchical semantics, by recursion on the instance depth
    (`fuel` at least the depth of the hierarchy). An instance of a module
    the design does not define is a machine with no outputs. -/
def Design.den (d : Design) : Nat → Module → Machine
  | 0, m => m.flatDen
  | n + 1, m => m.den fun k =>
      match d.find? (m.insts[k]).module with
      | some c => d.den n c
      | none => Mealy.const #[]

end VB
