-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import XBlue.Lower.Netlist
/-
  XBlue.Depth — how deep each register's next-state logic is.

  Measured on the compiled netlist (`Netlist.compile`), which is what the SV
  is printed from. A level is one logic operator: arithmetic, comparison,
  bitwise operator, mux or dynamic select. Slices, concatenation and
  extension are wiring and cost nothing. Registers, inputs, wire defaults and
  memories start at level 0. The count is per signal along its longest
  path, so it shows where `≫` chains make one rule compute from another's
  result (forwarding) instead of from cycle-start state.

  This is a structural estimate for comparing designs and finding long
  chains, not a timing analysis.
-/

namespace XBlue.Depth

variable {S : Sig}

def listOf {ι α : Type} {f : ι → Type} (g : ∀ {w}, f w → α) : {ws : List ι} → HList f ws → List α
  | [], .nil => []
  | _ :: _, .cons x xs => g x :: listOf g xs

def exprDepth {Γ : List Nat} (ds : List Nat) : {w : Nat} → Expr (Mem Γ) w → Nat
  | _, .const _ => 0
  | _, .var m => ds.getD m.idx 0
  | _, .binop _ a b => 1 + max (exprDepth ds a) (exprDepth ds b)
  | _, .cmp _ a b => 1 + max (exprDepth ds a) (exprDepth ds b)
  | _, .mulWide a b => 1 + max (exprDepth ds a) (exprDepth ds b)
  | _, .notOp a => 1 + exprDepth ds a
  | _, .slice e _ _ => exprDepth ds e
  | _, .concat a b => max (exprDepth ds a) (exprDepth ds b)
  | _, .mux c t e => 1 + max (exprDepth ds c) (max (exprDepth ds t) (exprDepth ds e))
  | _, .repeat_ _ e => exprDepth ds e
  | _, .sext e _ _ => exprDepth ds e
  | _, .zext e _ _ => exprDepth ds e
  | _, .dynSlice a i _ => 1 + max (exprDepth ds a) (exprDepth ds i)
  | _, .dynUpdate a i v => 1 + max (exprDepth ds a) (max (exprDepth ds i) (exprDepth ds v))
  | _, .aread _ i => 1 + exprDepth ds i

/-- Depth of every signal of a block, then of each register's next value
    and each wire's final value. -/
def blockDepths {Γ : List Nat} (ds : List Nat) : Block S Γ → List Nat × List Nat
  | .ret ρ ω _ _ => (listOf (fun m => ds.getD m.idx 0) ρ, listOf (fun m => ds.getD m.idx 0) ω)
  | .bind e b => blockDepths (exprDepth ds e :: ds) b

/-- `(register, depth)` for every register, deepest first, then outputs. -/
def report (d : Design S) : List (String × Nat) × List (String × Nat) :=
  let (rs, ws) := blockDepths (List.replicate (Base S).length 0) (compile d.sched)
  let regs := (listOf (fun s => s) d.regNames).zip rs
  let wires := (listOf (fun s => s) d.wireNames).zip ws
  let outNames := d.outputs.map fun ⟨_, m⟩ => d.wireNames.get m
  (regs.mergeSort (fun a b => a.2 ≥ b.2),
   (wires.filter fun (n, _) => outNames.contains n).mergeSort (fun a b => a.2 ≥ b.2))

def render (d : Design S) (top : Nat := 20) : String :=
  let (regs, outs) := report d
  let line := fun (p : String × Nat) => s!"  {p.2}\t{p.1}"
  "registers, deepest next-state logic first (levels):\n" ++
    "\n".intercalate ((regs.take top).map line) ++
    "\noutputs (levels):\n" ++ "\n".intercalate ((outs.take top).map line) ++ "\n"

end XBlue.Depth
