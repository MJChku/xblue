-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import XBlue.Lower
/-
  XBlue.KernelLint — does a design reduce in the kernel?

  Correspondence proofs check a lowered design
  with `kernel_rfl` / `decide +kernel`, so every helper a design calls at
  elaboration time must reduce in Lean's kernel. A helper defined by
  well-founded recursion (`String.foldl`, `termination_by`) or as a
  `partial def` does not: the kernel leaves it stuck, and the proof fails
  late, with a bare "declaration type mismatch".

  Two checks, both trivially true properties proved by `decide +kernel`;
  only their evaluation is the test. Each looks at every leaf through
  `leaf n := Nat.beq n n`, which needs the whole value of `n`, so a stuck
  leaf anywhere leaves it stuck and the build fails at the design.

  * `kernel_lint d` (cheap): `designOk d`, every
    leaf of the design itself — each rule's guard and written values, each
    name, reset value and default. A helper's result enters the design
    there, and lowering only copies it, so this catches a stuck helper
    without paying for lowering.
  * `kernel_lint_lowered d` (as costly as the correspondence proof's
    lowering): `ok (lower d)`, every leaf of the lowered module, so it also
    catches a stuck step in `Lower` itself.
-/

namespace XBlue.KernelLint

/-- A check that needs the whole value of `n`: `Nat.beq` reduces by GMP on a
    literal and gets stuck on anything else. (A check like `0 < n` would not
    do: `x + 1` reduces to `Nat.succ _` without looking at `x`.) -/
def leaf (n : Nat) : Bool := Nat.beq n n

/-- A name, through its length (`String.length` reduces on literals and on
    `++` / `toString` of them). -/
def name (s : String) : Bool := leaf s.length

/-! ### The lowered module -/

/-- Every leaf of an expression: values, variable numbers, widths. -/
def exprOk : {w : Nat} → VB.Expr w → Bool
  | w, .const v => leaf w && leaf v.toNat
  | _, .var x w => leaf x && leaf w
  | _, .mem m w a => leaf m && leaf w && exprOk a
  | _, .un _ a | _, .red _ a => exprOk a
  | _, .bin _ a b | _, .cmp _ a b | _, .shift _ a b | _, .concat a b => exprOk a && exprOk b
  | _, .mux c t e => exprOk c && exprOk t && exprOk e
  | _, .repl n e => leaf n && exprOk e
  | _, .zext v e | _, .sext v e => leaf v && exprOk e
  | _, .extract lo v e => leaf lo && leaf v && exprOk e
  | _, .dynExtract v e o => leaf v && exprOk e && exprOk o

def lvalueOk : VB.LVal → Bool
  | .var x lo v => leaf x && leaf lo && leaf v
  | .dyn x v o => leaf x && leaf v && exprOk o
  | .mem m a lo v => leaf m && exprOk a && leaf lo && leaf v

def stmtOk : VB.Stmt → Bool
  | .skip => true
  | .seq a b => stmtOk a && stmtOk b
  | .ite c t e => exprOk c && stmtOk t && stmtOk e
  | .assign _ l r => lvalueOk l && exprOk r

def combOk : VB.CombItem → Bool
  | .assign l e => lvalueOk l && exprOk e
  | .proc ws b => leaf ws.length && stmtOk b
  | .instOut k j l => leaf k && leaf j && lvalueOk l

/-- Every leaf of a lowered module reduces. True whenever it reduces at all. -/
def ok (m : VB.Module) : Bool :=
  name m.name && m.vars.all (fun d => name d.name && leaf d.width) &&
  m.mems.all (fun d => name d.name && leaf d.width && leaf d.depth) &&
  m.inputs.all leaf && m.outputs.all leaf && m.comb.all combOk && m.seq.all (fun b => stmtOk b.body)

/-! ### The design, before lowering -/

/-- Every leaf of a rule expression (variables are typed indices, skipped). -/
def rexprOk {V : Nat → Type} : {w : Nat} → XBlue.Expr V w → Bool
  | w, .const v => leaf w && leaf v.toNat
  | w, .var _ => leaf w
  | _, .binop _ a b => rexprOk a && rexprOk b
  | _, .cmp _ a b => rexprOk a && rexprOk b
  | _, .mulWide a b => rexprOk a && rexprOk b
  | _, .notOp a => rexprOk a
  | _, .slice e hi lo => rexprOk e && leaf hi && leaf lo
  | _, .concat a b => rexprOk a && rexprOk b
  | _, .mux c t e => rexprOk c && rexprOk t && rexprOk e
  | _, .repeat_ n e => leaf n && rexprOk e
  | _, .sext e t _ => rexprOk e && leaf t
  | _, .zext e t _ => rexprOk e && leaf t
  | _, .dynSlice a i s => rexprOk a && rexprOk i && leaf s
  | _, .dynUpdate a i v => rexprOk a && rexprOk i && rexprOk v
  | _, .aread _ i => rexprOk i

def writesOk {S : XBlue.Sig} : List (XBlue.Write S) → Bool
  | [] => true
  | w :: ws => leaf w.w && rexprOk w.val && writesOk ws

def arrayWritesOk {S : XBlue.Sig} : List (XBlue.ArrayWrite S) → Bool
  | [] => true
  | w :: ws => rexprOk w.en && rexprOk w.idx && rexprOk w.data &&
      (match w.mask with | some m => rexprOk m | none => true) && arrayWritesOk ws

def schedOk {S : XBlue.Sig} : XBlue.Sched S → Bool
  | .skip => true
  | .rule n a => name n && rexprOk a.guard && writesOk a.writes && arrayWritesOk a.arrayWrites
  | .seq a b => schedOk a && schedOk b
  | .par a b => schedOk a && schedOk b

def namesOk {ι : Type} : {ws : List ι} → XBlue.HList (fun _ => String) ws → Bool
  | _, .nil => true
  | _, .cons n ns => name n && namesOk ns

def envOk : {ws : List Nat} → XBlue.Env ws → Bool
  | _, .nil => true
  | _, .cons v vs => leaf v.toNat && envOk vs

/-- Every leaf of a design: names, reset values, wire defaults, outputs and
    the schedule's rules. True whenever it reduces at all. -/
def designOk {S : XBlue.Sig} (d : XBlue.Design S) : Bool :=
  namesOk d.regNames && namesOk d.wireNames && namesOk d.inpNames && namesOk d.arrNames &&
  leaf d.outputs.length && envOk d.reset && envOk d.wireInit && schedOk d.sched

/-- `kernel_lint d`: the design `d` reduces in the kernel
    (`decide +kernel` on `designOk d = true`). -/
macro "kernel_lint " d:term : command =>
  `(command| example : XBlue.KernelLint.designOk $d = true := by decide +kernel)

/-- `kernel_lint_lowered d`: the lowered design `d` reduces in the kernel
    (`decide +kernel` on `ok (lower d) = true`). -/
macro "kernel_lint_lowered " d:term : command =>
  `(command| example : XBlue.KernelLint.ok (XBlue.Lower.lower $d) = true := by decide +kernel)

end XBlue.KernelLint
