-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import VB.Sched

/-!
# Flattening

`flatten d n m` inlines every instance of `m` (recursively, `n` levels):
the child's variables and memories are appended under the prefix
`<instance>__`, its input ports become nets driven by the actuals, each
`instOut` item becomes an assignment from the child's output variable, the
child's combinational items and clocked blocks are appended, and the
combined combinational items are rescheduled.

Soundness (`Equiv (flatten d n m).flatDen (d.den n m)`) is stated in
`VB/PLAN.md`; it is checked by co-simulation in `VB.Main` (`vb flatcheck`).
-/

namespace VB

/-- Extend or truncate to `w` with zeros. -/
def zextTo {v : Nat} (e : Expr v) (w : Nat) : Expr w :=
  if h : v = w then h ▸ e else .zext w e

def CombItem.rename (fv : VarId → VarId) (fm : MemId → MemId) : CombItem → CombItem
  | .assign lv e => .assign (lv.rename fv fm) (e.rename fv fm)
  | .proc ws b => .proc (ws.map fv) (b.rename fv fm)
  | .instOut k j lv => .instOut k j (lv.rename fv fm)

/-! ### The inlined module, in closed form

`inlineMod m cfs` inlines the already flattened children `cfs[k]` of the
instances of `m` (before rescheduling): variable and memory blocks are
appended after the parent's, in instance order. -/

/-- First variable index of instance `k`'s block. -/
def flatOffV (m : Module) (cfs : Array Module) (k : Nat) : Nat :=
  m.vars.size + ((List.range k).map fun j => (cfs[j]!).vars.size).sum

/-- First memory index of instance `k`'s block. -/
def flatOffM (m : Module) (cfs : Array Module) (k : Nat) : Nat :=
  m.mems.size + ((List.range k).map fun j => (cfs[j]!).mems.size).sum

/-- Where child output `j` of instance `k` lives in the flat module, with its width. -/
def flatOut (m : Module) (cfs : Array Module) (k j : Nat) : Nat × Nat :=
  match (cfs[k]?).bind (·.outputs[j]?) with
  | some x => (x + flatOffV m cfs k, (((cfs[k]?).getD default).vars.getD x default).width)
  | none => (0, 0)

/-- The items driving a child's input ports from the actuals. -/
def flatDrivers (inst : Inst) (cf : Module) (vo : Nat) : List CombItem :=
  (List.range cf.inputs.size).map fun j =>
    let x := cf.inputs[j]!
    let a := inst.ins.getD j default
    let w := (cf.vars.getD x default).width
    .assign (.var (x + vo) 0 w) (zextTo a.e w)

/-- The parent's item with an instance output read from the child's output variable. -/
def flatOwnItem (m : Module) (cfs : Array Module) : CombItem → CombItem
  | .instOut k j lv =>
      let (x, w) := flatOut m cfs k j
      .assign lv (zextTo (.var x w) lv.width)
  | it => it

def flatOwn (m : Module) (cfs : Array Module) : Array CombItem :=
  m.comb.map (flatOwnItem m cfs)

def flatVarsBlk (m : Module) (cfs : Array Module) (k : Nat) : List VarDecl :=
  (cfs[k]!).vars.toList.map fun v => { v with name := (m.insts[k]!).name ++ "__" ++ v.name }

def flatMemsBlk (m : Module) (cfs : Array Module) (k : Nat) : List MemDecl :=
  (cfs[k]!).mems.toList.map fun x => { x with name := (m.insts[k]!).name ++ "__" ++ x.name }

def flatSeqBlk (m : Module) (cfs : Array Module) (k : Nat) : List SeqBlock :=
  (cfs[k]!).seq.toList.map fun b =>
    { clock := (m.insts[k]!).name ++ "__" ++ b.clock,
      body := b.body.rename (· + flatOffV m cfs k) (· + flatOffM m cfs k) }

def flatCombBlk (m : Module) (cfs : Array Module) (k : Nat) : List CombItem :=
  flatDrivers (m.insts[k]!) (cfs[k]!) (flatOffV m cfs k) ++
    (cfs[k]!).comb.toList.map (·.rename (· + flatOffV m cfs k) (· + flatOffM m cfs k))

def inlineMod (m : Module) (cfs : Array Module) : Module :=
  let ks := List.range m.insts.size
  { m with
    vars := m.vars ++ (ks.flatMap (flatVarsBlk m cfs)).toArray
    mems := m.mems ++ (ks.flatMap (flatMemsBlk m cfs)).toArray
    seq := m.seq ++ (ks.flatMap (flatSeqBlk m cfs)).toArray
    notes := m.notes ++ (ks.flatMap fun k =>
      (cfs[k]!).notes.toList.map ((m.insts[k]!).name ++ "__" ++ ·)).toArray
    insts := #[]
    comb := flatOwn m cfs ++ (ks.flatMap (flatCombBlk m cfs)).toArray }

/-- Inline every instance of `m`, recursively (`fuel` levels), and reschedule. -/
def flatten (d : Design) : Nat → Module → Except String Module
  | 0, m =>
      if m.insts.isEmpty then pure m
      else throw s!"flatten: hierarchy deeper than the bound at {m.name}"
  | fuel + 1, m => do
      if m.insts.isEmpty then return m
      let cfs ← m.insts.toList.mapM fun inst => do
        let some c := d.find? inst.module | throw s!"flatten: unknown module {inst.module}"
        flatten d fuel c
      let m1 := inlineMod m cfs.toArray
      let comb ← schedule m1 (fun _ _ => #[])
      let m2 := { m1 with comb }
      return { m2 with outDeps := outDeps m2 (fun _ _ => #[]) }

end VB
