-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import XBlue.Lower

/-!
# Direct lowering

`lower` goes through the typed `Block` compiler, which renames every signal
at every bind; on a large design that is slow both in compiled code and in
the kernel. `lowerFast` builds the same module directly from the schedule:
it follows `compileSched` step by step, keeping the current *variable
number* of every register, wire and array port instead of its `Mem`.

`walk` is written over any monad, with the expression translation as a
parameter: `lowerFast` runs it in `Id` with `Expr.toVB`, and the emitter
(`XBlue.Emit`) runs it with a translation that keeps the input's sharing.

`lowerFast_eq : lowerFast d n = lower d n` is stated, with a proof plan, in
`XBlue/PROOF-TODO.md` (package L5).
-/

namespace XBlue
namespace Lower
namespace Fast

open VB (VarId MemId CombItem Stmt)

variable {S : Sig}

/-- A write port by the variables of its signals. -/
structure Port where
  en : VarId
  idx : VarId
  data : VarId
  mask : Option VarId

/-- The variable currently holding each register, wire and input, and the
    write ports issued so far for each array (by position). -/
structure NS where
  regs : List VarId
  wires : List VarId
  inps : List VarId
  arrw : List (List Port)

/-- Binds emitted so far, newest first; `k` is the next temporary. -/
structure Acc where
  binds : List CombItem
  temps : List Nat
  k : Nat

namespace NS

def vid (ν : NS) : ∀ w, Src S w → VarId
  | _, .reg m => ν.regs.getD m.idx 0
  | _, .wire m => ν.wires.getD m.idx 0
  | _, .inp m => ν.inps.getD m.idx 0
  | _, .arr _ => 0

def cur (ν : NS) {w : Nat} : Dst S w → VarId
  | .reg m => ν.regs.getD m.idx 0
  | .wire m => ν.wires.getD m.idx 0

def write (ν : NS) {w : Nat} : Dst S w → VarId → NS
  | .reg m, x => { ν with regs := ν.regs.set m.idx x }
  | .wire m, x => { ν with wires := ν.wires.set m.idx x }

end NS

/-- The memory read by `aread` of a source: its array position. -/
def mid : ∀ w, Src S w → MemId
  | _, .arr m => m.idx
  | _, _ => 0

/-- Pick `a[i]` where `p i`, else `b[i]`. -/
def selL {α : Type} (p : Nat → Bool) (a b : List α) : List α :=
  (List.zip a b).zipIdx.map fun ((x, y), i) => if p i then y else x

section
variable {M : Type → Type} [Monad M]
  (tr : ∀ {w}, RExpr S w → NS → M (VB.Expr w))

/-- Bind the next temporary to `e`. -/
def bind (d : Design S) {u : Nat} (e : VB.Expr u) (acc : Acc) : VarId × Acc :=
  (tempId d acc.k, ⟨.assign (.var (tempId d acc.k) 0 u) e :: acc.binds, u :: acc.temps, acc.k + 1⟩)

def writes (d : Design S) (pre : NS) (g : VarId) : List (Write S) → NS → Acc → M (NS × Acc)
  | [], ν, acc => pure (ν, acc)
  | wr :: ws, ν, acc => do
    let v ← tr wr.val pre
    let (t, acc) := bind d (.mux (.var g 1) v (.var (ν.cur wr.dst) wr.w)) acc
    writes d pre g ws (ν.write wr.dst t) acc

def arrayWrites (d : Design S) (pre : NS) (g : VarId) : List (ArrayWrite S) → NS → Acc → M (NS × Acc)
  | [], ν, acc => pure (ν, acc)
  | wr :: ws, ν, acc => do
    let en ← tr wr.en pre
    let (en, acc) := bind d (.mux (.var g 1) en (.const 0)) acc
    let ix ← tr wr.idx pre
    let (ix, acc) := bind d ix acc
    let dt ← tr wr.data pre
    let (dt, acc) := bind d dt acc
    let mk ← tr (wr.mask.getD (.const 0)) pre
    let (mk, acc) := bind d mk acc
    let p : Port := ⟨en, ix, dt, wr.mask.map fun _ => mk⟩
    arrayWrites d pre g ws
      { ν with arrw := ν.arrw.modify wr.dst.idx (· ++ [p]) } acc

def action (d : Design S) (a : Action S) (ν : NS) (acc : Acc) : M (NS × Acc) := do
  let g ← tr a.guard ν
  let (g, acc) := bind d g acc
  let (ν', acc) ← writes tr d ν g a.writes ν acc
  arrayWrites tr d ν g a.arrayWrites ν' acc

def sched (d : Design S) : Sched S → NS → Acc → M (NS × Acc)
  | .skip, ν, acc => pure (ν, acc)
  | .rule _ a, ν, acc => action tr d a ν acc
  | .seq a b, ν, acc => do
    let (ν, acc) ← sched d a ν acc
    sched d b ν acc
  | .par a b, ν, acc => do
    let (νa, acc) ← sched d a ν acc
    let (νb, acc) ← sched d b ν acc
    pure (⟨selL b.regFp νa.regs νb.regs, selL b.wireFp νa.wires νb.wires, νa.inps,
      selL b.arrFp νa.arrw νb.arrw⟩, acc)

end

/-- Variables at the start of the cycle. -/
def init (S : Sig) : NS :=
  ⟨(List.range S.regs.length).map (regId S), (List.range S.wires.length).map (initId S),
   (List.range S.inps.length).map (inpId S), S.arrs.map fun _ => []⟩

/-- Flops and write ports from the final variables. -/
def finalStmts (d : Design S) (ν : NS) : List Stmt :=
  (indices S.regs).map (fun ⟨_, m⟩ => regStmt d m (ν.regs.getD m.idx 0)) ++
  (indices S.arrs).flatMap (fun ⟨shape, m⟩ => (ν.arrw.getD m.idx []).map fun p =>
    portStmt shape m.idx p.en p.idx p.data p.mask)

def outputItems (d : Design S) (ν : NS) : List CombItem :=
  (d.outputs.zipIdx).map fun (⟨w, m⟩, j) => .assign (.var (outId S j) 0 w) (.var (ν.wires.getD m.idx 0) w)

def body (d : Design S) (r : NS × Acc) : Body :=
  ⟨r.2.binds.reverse, r.2.temps.reverse, finalStmts d r.1, outputItems d r.1⟩

end Fast

variable {S : Sig}

/-- **Direct lowering**: the module of `lower`, built without the typed block. -/
def lowerFast (d : Design S) (moduleName : String := "Rules") : VB.Module :=
  assemble d moduleName <| Fast.body d <|
    Id.run (Fast.sched (M := Id) (fun e ν => pure (e.toVB ν.vid Fast.mid)) d d.sched
      (Fast.init S) ⟨[], [], 0⟩)

end Lower
end XBlue
