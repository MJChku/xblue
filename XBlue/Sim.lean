-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import XBlue.Core.Rule
/-
  XBlue.Sim — run a design cycle by cycle on named inputs, reading named
  outputs. This is `Design.cycle` itself, evaluated; nothing is re-modelled.
-/

namespace XBlue.Sim

variable {S : Sig}

def envOf : {ws : List Nat} → HList (fun _ => String) ws → (String → Nat) → Env ws
  | [], .nil, _ => .nil
  | w :: _, .cons n ns, f => .cons (BitVec.ofNat w (f n)) (envOf ns f)

/-- Registers and arrays carried from one cycle to the next. -/
structure Run (S : Sig) where
  regs : Env S.regs
  arrs : Arrays S.arrs

def start (d : Design S) : Run S := ⟨d.reset, Arrays.zero S.arrs⟩

/-- One cycle. Unnamed inputs are zero. Returns every output's value. -/
def step (d : Design S) (r : Run S) (inp : List (String × Nat)) :
    Run S × List (String × Nat) :=
  let s := d.cycle (envOf d.inpNames fun n => (inp.lookup n).getD 0) r.regs r.arrs
  (⟨s.regs, s.next⟩, d.outputs.map fun ⟨_, m⟩ => (d.wireNames.get m, (s.wires.get m).toNat))

/-- Outputs of each cycle of a script. -/
def run (d : Design S) (script : List (List (String × Nat))) : List (List (String × Nat)) :=
  (script.foldl (fun (r, acc) inp => let (r', o) := step d r inp; (r', acc.push o))
    (start d, #[])).2.toList

end XBlue.Sim
