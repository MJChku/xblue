-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import VB.Syntax

/-!
# Scheduling the combinational part

`schedule` puts a module's combinational items in an order in which every
item comes after every item that writes a variable it reads (a topological
order of the item graph), and rejects a combinational loop. An instance
output item `instOut k j` reads exactly the actuals of the child's input
ports that output `j` depends on (`Module.outDeps` of the child), so a
feedback path through an instance is a loop only if it is one bit-for-bit at
port granularity.

`outDeps` computes, for each output port, the input ports it depends on
combinationally (as a bit set per variable, propagated in schedule order).
-/

namespace VB

/-- The variables an item reads and writes; `kidDeps k j` is the list of
    input ports of instance `k` that its output `j` depends on. -/
def CombItem.readsWith (m : Module) (kidDeps : Nat → Nat → Array Nat) : CombItem → List VarId
  | .assign lv e => lv.reads ++ e.reads
  | .proc ws body => body.reads.filter (fun x => !ws.contains x)
  | .instOut k j lv =>
      let ins := (m.insts[k]?.map (·.ins)).getD #[]
      lv.reads ++ (kidDeps k j).toList.flatMap fun i => (ins[i]?.map fun a => a.e.reads).getD []

def CombItem.writes : CombItem → List VarId
  | .assign lv _ => lv.target.toList
  | .proc ws _ => ws
  | .instOut _ _ lv => lv.target.toList

/-! ### Kahn's algorithm, as pure functions

The scheduler is split into pure, structurally recursive pieces so that it
can be reasoned about (`VB.Proof.Kahn`): the dependency edges, their
successor lists and in-degrees, and a fuel-bounded queue loop. -/

/-- One more than the largest variable any item writes, at least the number
    of variables (so every written variable has a slot in `schedWriters`). -/
def writerBound (m : Module) : Nat :=
  m.comb.foldl (fun b it => it.writes.foldl (fun b x => max b (x + 1)) b) m.vars.size

/-- For each variable, the items (by index) that write it. -/
def schedWriters (m : Module) : Array (Array Nat) :=
  (List.range m.comb.size).foldl
    (fun w i => (m.comb[i]!).writes.foldl (fun w x => w.modify x (·.push i)) w)
    (Array.replicate (writerBound m) #[])

/-- The edges `(p, i)` of the dependency graph: item `p` writes a variable
    item `i` reads (`p ≠ i`), with multiplicity. -/
def schedEdges (m : Module) (kidDeps : Nat → Nat → Array Nat) : List (Nat × Nat) :=
  let w := schedWriters m
  (List.range m.comb.size).flatMap fun i =>
    ((m.comb[i]!).readsWith m kidDeps).eraseDups.flatMap fun x =>
      (w.getD x #[]).toList.filterMap fun p =>
        if p != i && p < m.comb.size then some (p, i) else none

def kahnSucc (n : Nat) (E : List (Nat × Nat)) : Array (Array Nat) :=
  E.foldl (fun s e => s.modify e.1 (·.push e.2)) (Array.replicate n #[])

def kahnIndeg (n : Nat) (E : List (Nat × Nat)) : Array Nat :=
  E.foldl (fun d e => d.modify e.2 (· + 1)) (Array.replicate n 0)

/-- Decrement the in-degree of `j`, queueing it if it reaches 0. -/
def kahnRelax (st : Array Nat × Array Nat) (j : Nat) : Array Nat × Array Nat :=
  let d := st.2.modify j (· - 1)
  if d.getD j 1 == 0 then (st.1.push j, d) else (st.1, d)

/-- Finish item `i`: decrement its successors' in-degrees, queueing those
    that reach 0. -/
def kahnStep (succ : Array (Array Nat)) (i : Nat) (ready : Array Nat) (indeg : Array Nat) :
    Array Nat × Array Nat :=
  (succ.getD i #[]).foldl kahnRelax (ready, indeg)

/-- The queue loop (`fuel` bounds the number of items taken); returns the
    queue, the number of items taken, and the in-degrees. -/
def kahnLoop (succ : Array (Array Nat)) : Nat → Array Nat → Nat → Array Nat →
    Array Nat × Nat × Array Nat
  | 0, ready, head, indeg => (ready, head, indeg)
  | fuel + 1, ready, head, indeg =>
      if head < ready.size then
        let r := kahnStep succ ready[head]! ready indeg
        kahnLoop succ fuel r.1 (head + 1) r.2
      else (ready, head, indeg)

def kahnRun (n : Nat) (E : List (Nat × Nat)) : Array Nat × Nat × Array Nat :=
  let indeg := kahnIndeg n E
  let ready := ((List.range n).filter fun i => indeg.getD i 1 == 0).toArray
  kahnLoop (kahnSucc n E) (n + 1) ready 0 indeg

/-- A topological order of `m.comb` (Kahn's algorithm, ready items taken in
    source order), or the names of variables on a combinational loop. -/
def schedule (m : Module) (kidDeps : Nat → Nat → Array Nat) : Except String (Array CombItem) :=
  let items := m.comb
  let n := items.size
  let (ready, head, indeg) := kahnRun n (schedEdges m kidDeps)
  if head == n && ready.size == n then .ok (ready.map fun i => items[i]!)
  else
    let stuck := (List.range n).filter (fun i => indeg.getD i 0 > 0)
    let names := (stuck.flatMap fun i => items[i]!.writes).eraseDups.take 12 |>.map
      fun x => (m.vars[x]?.map (·.name)).getD s!"#{x}"
    .error s!"combinational loop in module {m.name} through {names}"

/-- Bits set in a natural number, ascending. -/
def bitsOf (x : Nat) : Array Nat :=
  ((List.range (x.log2 + 1)).filter fun i => x.testBit i).toArray

/-- Record that input port `j` is an input of its variable: set bit `j`. -/
def depInput (m : Module) (dep : Array Nat) (j : Nat) : Array Nat :=
  let x := m.inputs[j]!
  if x < dep.size then dep.set! x (dep[x]! ||| (1 <<< j)) else dep

/-- Add the dependency set `d` to variable `x`. -/
def depAdd (d : Nat) (dep : Array Nat) (x : VarId) : Array Nat :=
  if x < dep.size then dep.set! x (dep[x]! ||| d) else dep

/-- One item: its written variables depend on everything it reads. -/
def depItem (m : Module) (kidDeps : Nat → Nat → Array Nat) (dep : Array Nat) (it : CombItem) :
    Array Nat :=
  let d := (it.readsWith m kidDeps).foldl (fun acc x => acc ||| dep.getD x 0) 0
  it.writes.foldl (depAdd d) dep

/-- For each output port, the input ports it depends on, assuming `m.comb`
    is scheduled. -/
def outDeps (m : Module) (kidDeps : Nat → Nat → Array Nat) : Array (Array Nat) :=
  let dep0 := (List.range m.inputs.size).foldl (depInput m) (Array.replicate m.vars.size 0)
  let dep := m.comb.foldl (depItem m kidDeps) dep0
  m.outputs.map fun x => bitsOf (dep.getD x 0)

end VB
