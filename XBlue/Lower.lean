-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import XBlue.Lower.Netlist
import XBlue.Core.Names
import VB.Sched

/-!
# Lowering a rule design to a `VB` module

`lower d` compiles the schedule to a straight-line `Block` (`XBlue.compile`,
proved against `Sched.run` by `compile_correct`) and prints the block as a
`VB.Module`:

* variables, by number: `clk` (0), `rst` (1), the inputs, the registers
  (`isState`), one `<wire>_init` per wire (its default), the outputs, then
  one temporary `_t<k>` per bind of the block;
* one memory per array (`depth` words of `dw` bits);
* combinational items, in this order: the wire defaults, one `assign` per
  bind (its expression translated by `Expr.toVB`), the outputs;
* one clocked block: each register loads its reset value when `rst` is high
  and its final signal otherwise; then every array write port, in order, as
  nonblocking writes of the addressed word (lane by lane under a mask).

The VB semantics numbers variables, so the user's names play no part in the
meaning of the lowered module (`wellNamed` is checked only for emission).

`ruleMachine d` is the rule design as a machine on the lowered module's
ports; `XBlue/PROOF-TODO.md` states the correctness theorem
`Mealy.Equiv (lower d).flatDen (ruleMachine d)` and plans its proof.
-/

namespace XBlue
namespace Lower

open VB (VarId MemId CombItem Stmt LVal VarDecl MemDecl Val)

variable {S : Sig}

/-- Entries of a heterogeneous list, retaining their index. -/
def entries {ι : Type} {f : ι → Type} : {ws : List ι} → HList f ws → List (Sigma f)
  | _, .nil => []
  | _, .cons x xs => ⟨_, x⟩ :: entries xs

def indices {ι : Type} (ws : List ι) : List (Sigma (Mem ws)) := entries (HList.mems ws)

/-! ## Variable layout -/

def clkId : VarId := 0
def rstId : VarId := 1
def inpId (S : Sig) (i : Nat) : VarId := 2 + i
def regId (S : Sig) (i : Nat) : VarId := 2 + S.inps.length + i
def initId (S : Sig) (i : Nat) : VarId := 2 + S.inps.length + S.regs.length + i
def outBase (S : Sig) : VarId := 2 + S.inps.length + S.regs.length + S.wires.length
def outId (S : Sig) (j : Nat) : VarId := outBase S + j
def tempId (d : Design S) (k : Nat) : VarId := outBase S + d.outputs.length + k

/-- The `VB` variable of position `p` of the block's base signals
    `Base S = regs ++ inps ++ wires ++ arrays`. -/
def baseVar (S : Sig) (p : Nat) : VarId :=
  if p < S.regs.length then regId S p
  else if p < S.regs.length + S.inps.length then inpId S (p - S.regs.length)
  else if p < S.regs.length + S.inps.length + S.wires.length then
    initId S (p - S.regs.length - S.inps.length)
  else 0

/-- The `VB` memory of position `p` of the base signals (an array). -/
def baseMem (S : Sig) (p : Nat) : MemId := p - (S.regs.length + S.inps.length + S.wires.length)

/-- Extend a numbering of `Γ` with the signal bound last. -/
def consId {Γ : List Nat} {u : Nat} (x : Nat) (f : ∀ w, Mem Γ w → Nat) : ∀ w, Mem (u :: Γ) w → Nat
  | _, .here => x
  | _, .there m => f _ m

/-! ## Statements -/

/-- A register's flop: reset value under `rst`, else the next value `next`. -/
def regStmt (d : Design S) {w : Nat} (m : Mem S.regs w) (next : VarId) : Stmt :=
  .ite (.var rstId 1) (.assign true (.var (regId S m.idx) 0 w) (.const (d.reset.get m)))
    (.assign true (.var (regId S m.idx) 0 w) (.var next w))

/-- Lane `l` of a masked write port of memory `k`. -/
def laneStmt (shape : ArrayShape) (k : MemId) (en idx data mask : VarId) (l : Nat) : Stmt :=
  let g := shape.granule
  let lw := Memory.laneWidth shape.2 g l
  .ite (.bin .and (.var en 1) (.extract l 1 (.var mask (Memory.maskWidth shape.2 g))))
    (.assign true (.mem k (.var idx shape.1) (g * l) lw) (.extract (g * l) lw (.var data shape.2)))
    .skip

/-- One write port of memory `k`, by the variables of its signals. -/
def portStmt (shape : ArrayShape) (k : MemId) (en idx data : VarId) : Option VarId → Stmt
  | none => .ite (.var en 1) (.assign true (.mem k (.var idx shape.1) 0 shape.2) (.var data shape.2)) .skip
  | some mask => (List.range (Memory.maskWidth shape.2 shape.granule)).foldr
      (fun l acc => .seq (laneStmt shape k en idx data mask l) acc) .skip

/-- `s₁; s₂; …` -/
def seqAll : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: ss => .seq s (seqAll ss)

/-- The flops and write ports of the final signals of a block. -/
def finalStmts (d : Design S) {Γ : List Nat} (vid : ∀ w, Mem Γ w → Nat)
    (regs : HList (Mem Γ) S.regs) (arrw : AWs Γ S.arrs) : List Stmt :=
  (indices S.regs).map (fun ⟨_, m⟩ => regStmt d m (vid _ (regs.get m))) ++
  (indices S.arrs).flatMap (fun ⟨shape, m⟩ => (arrw.get m).map fun p =>
    portStmt shape m.idx (vid _ p.en) (vid _ p.idx) (vid _ p.data) (p.mask.map (vid _)))

/-- The output assignments. -/
def outputItems (d : Design S) {Γ : List Nat} (vid : ∀ w, Mem Γ w → Nat)
    (wires : HList (Mem Γ) S.wires) : List CombItem :=
  (d.outputs.zipIdx).map fun (⟨w, m⟩, j) => .assign (.var (outId S j) 0 w) (.var (vid w (wires.get m)) w)

/-- The wire defaults. -/
def defaultItems (d : Design S) : List CombItem :=
  (indices S.wires).map fun ⟨w, m⟩ => .assign (.var (initId S m.idx) 0 w) (.const (d.wireInit.get m))

/-- What a block lowers to: its bind assignments, the widths of its
    temporaries, the clocked statements and the output assignments. -/
structure Body where
  binds : List CombItem
  temps : List Nat
  seq : List Stmt
  outs : List CombItem

/-- Print a block whose signals are numbered by `vid` (variables) and `mid`
    (memories); the `k`-th bind defines `_t<k>`. -/
def blockBody (d : Design S) : {Γ : List Nat} → (∀ w, Mem Γ w → Nat) → (∀ w, Mem Γ w → Nat) →
    Nat → Block S Γ → Body
  | _, vid, _, _, .ret regs wires _ arrw =>
      ⟨[], [], finalStmts d vid regs arrw, outputItems d vid wires⟩
  | _, vid, mid, k, .bind (u := u) e b =>
      let r := blockBody d (consId (tempId d k) vid) (consId 0 mid) (k + 1) b
      ⟨.assign (.var (tempId d k) 0 u) (e.toVB vid mid) :: r.binds, u :: r.temps, r.seq, r.outs⟩

/-! ## The module -/

def names {ι : Type} {ws : List ι} (h : HList (fun _ => String) ws) : List String :=
  (entries h).map (·.2)

/-- The lowered module from the printed block. -/
def assemble (d : Design S) (moduleName : String) (b : Body) : VB.Module :=
  let decl (n : String) (w : Nat) : VarDecl := { name := n, width := w }
  let inps := (indices S.inps).map fun ⟨w, m⟩ => decl (d.inpNames.get m) w
  let regs := (indices S.regs).map fun ⟨w, m⟩ =>
    ({ name := d.regNames.get m, width := w, isState := true } : VarDecl)
  let inits := (indices S.wires).map fun ⟨w, m⟩ => decl (Names.initName (d.wireNames.get m)) w
  let outs := d.outputs.map fun ⟨w, m⟩ => decl (d.wireNames.get m) w
  let temps := b.temps.zipIdx.map fun (w, k) => decl (Names.tempName k) w
  let mems := (indices S.arrs).map fun ⟨shape, m⟩ =>
    ({ name := d.arrNames.get m, width := shape.2, depth := shape.depth } : MemDecl)
  let m : VB.Module :=
    { name := moduleName
      vars := (decl "clk" 1 :: decl "rst" 1 :: inps ++ regs ++ inits ++ outs ++ temps).toArray
      mems := mems.toArray
      inputs := (clkId :: rstId :: (List.range S.inps.length).map (inpId S)).toArray
      outputs := ((List.range d.outputs.length).map (outId S)).toArray
      comb := (defaultItems d ++ b.binds ++ b.outs).toArray
      seq := #[{ clock := "clk", body := seqAll b.seq }] }
  { m with outDeps := VB.outDeps m (fun _ _ => #[]) }

/-- **The lowering** (reference version, for proofs). -/
def lower (d : Design S) (moduleName : String := "Rules") : VB.Module :=
  assemble d moduleName
    (blockBody d (fun _ m => baseVar S m.idx) (fun _ m => baseMem S m.idx) 0 (compile d.sched))

/-! ## The rule design as a machine on the lowered ports -/

/-- Persistent rule state: registers and packed arrays. -/
structure RuleState (S : Sig) where
  regs : Env S.regs
  arrs : Arrays S.arrs

/-- The inputs of the rule design from the lowered module's port values
    (`clk`, `rst`, then the inputs). -/
def decodeInputs (S : Sig) (i : Array Val) : Env S.inps :=
  (HList.mems S.inps).map fun {w} m => (i.getD (2 + m.idx) (Val.zero w)).get w

/-- `rst` from the port values. -/
def resetOf (i : Array Val) : Bool := ((i.getD 1 (Val.zero 1)).get 1).getLsbD 0

/-- The rule design as a Mealy machine with the lowered module's ports:
    outputs are the output wires after the cycle's schedule; the next state
    is the scheduled registers (the reset values when `rst` is high) and the
    arrays after the cycle's write ports. Every state is initial (the
    lowered module's registers have no declared initial value either). -/
def ruleMachine (d : Design S) : VB.Machine where
  S := RuleState S
  init _ := True
  out s i :=
    let t := d.cycle (decodeInputs S i) s.regs s.arrs
    (d.outputs.map fun ⟨w, m⟩ => (⟨w, t.wires.get m⟩ : Val)).toArray
  next s i :=
    let t := d.cycle (decodeInputs S i) s.regs s.arrs
    ⟨if resetOf i then d.reset else t.regs, t.next⟩

/-- The designs the lowering is exact for: every array read is a word read
    (`aread`) of an array, of the array's word width; no rule reads a whole
    packed array as a value (the lowering keeps arrays as `VB` memories). -/
def Src.isArr {w : Nat} : Src S w → Bool
  | .arr _ => true
  | _ => false

/-- `aread` of `v` reads words of `dw` bits of an array of that word width. -/
def Src.wordOk {mw : Nat} (dw : Nat) : Src S mw → Bool
  | .arr (shape := sh) _ => sh.2 == dw
  | _ => false

def exprSupported {w : Nat} : RExpr S w → Bool
  | .const _ => true
  | .var v => !Src.isArr v
  | .binop _ a b | .cmp _ a b | .mulWide a b | .concat a b => exprSupported a && exprSupported b
  | .notOp a | .slice a _ _ | .repeat_ _ a | .sext a _ _ | .zext a _ _ => exprSupported a
  | .mux c t e => exprSupported c && exprSupported t && exprSupported e
  | .dynSlice a i _ => exprSupported a && exprSupported i
  | .dynUpdate a i v => exprSupported a && exprSupported i && exprSupported v
  | @Expr.aread _ _ dw _ v i => Src.wordOk dw v && exprSupported i

def Action.supported (a : Action S) : Bool :=
  exprSupported a.guard && a.writes.all (fun wr => exprSupported wr.val) &&
  a.arrayWrites.all fun wr => exprSupported wr.en && exprSupported wr.idx &&
    exprSupported wr.data && (wr.mask.all exprSupported)

def Sched.supported : Sched S → Bool
  | .skip => true
  | .rule _ a => Action.supported a
  | .seq a b | .par a b => Sched.supported a && Sched.supported b

/-! ## The state relation of the correctness theorem -/

/-- `VB` memory `m.idx` holds the words of packed array `m` (every address;
    out-of-range words read 0 on both sides). -/
def MemRel (arrs : Arrays S.arrs) (μ : VB.Mems) : Prop :=
  ∀ shape (m : Mem S.arrs shape) (i : Nat),
    ((μ.getD m.idx #[]).getD i (Val.zero shape.2)).get shape.2 =
      (arrs.get m).extractLsb' (i * shape.2) shape.2

/-- A state of the lowered module stands for a rule state: it has the
    module's shape, its register variables hold the registers and its
    memories the arrays. -/
def StateRel (d : Design S) (moduleName : String) (s : VB.FState) (r : RuleState S) : Prop :=
  (lower d moduleName).okState s = true ∧
  (∀ w (m : Mem S.regs w), (s.regs.getD (regId S m.idx) (Val.zero w)).get w = r.regs.get m) ∧
  MemRel r.arrs s.mems

/-! ## Names -/

/-- All names of the lowered module's variables and memories. -/
def allNames (m : VB.Module) : List String :=
  m.vars.toList.map (·.name) ++ m.mems.toList.map (·.name)

/-- The emitted SystemVerilog names every variable and memory distinctly. -/
def wellNamed (m : VB.Module) : Bool :=
  let ns := allNames m
  ns.eraseDups.length == ns.length

end Lower
end XBlue
