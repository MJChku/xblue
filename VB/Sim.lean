-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import VB.Sem

/-!
# The executable simulator

`Module.step` is one cycle of a module without instances: the outputs and
the next state, computed from one evaluation of the combinational part.
`step_out`/`step_next` say it is exactly `Module.flatDen`.
-/

namespace VB

def Module.step (m : Module) (s : FState) (inp : Array Val) : Array Val × FState :=
  let ρ := m.cycleEnv (fun _ _ => #[]) s inp
  (m.readOuts ρ, m.nextF ρ s)

theorem Module.step_out (m : Module) (s : FState) (i : Array Val) :
    (m.step s i).1 = m.flatDen.out s i := rfl

theorem Module.step_next (m : Module) (s : FState) (i : Array Val) :
    (m.step s i).2 = m.flatDen.next s i := rfl

/-- Run from `s` on a list of inputs, collecting outputs. -/
def Module.simulate (m : Module) : FState → List (Array Val) → List (Array Val) × FState
  | s, [] => ([], s)
  | s, i :: is =>
      let r := m.step s i
      let rest := m.simulate r.2 is
      (r.1 :: rest.1, rest.2)

/-- The simulator computes the semantics' outputs and final state. -/
theorem Module.simulate_eq (m : Module) (s : FState) (is : List (Array Val)) :
    m.simulate s is = (m.flatDen.outs s is, m.flatDen.run s is) := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih =>
      simp only [Module.simulate, ih]; rfl

/-! ## Pseudo-random stimulus (splitmix64) -/

structure Rng where
  s : UInt64

def Rng.next (g : Rng) : UInt64 × Rng :=
  let s := g.s + 0x9E3779B97F4A7C15
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), ⟨s⟩)

/-- A uniformly random value of width `w`. -/
def Rng.bits (g : Rng) (w : Nat) : Nat × Rng := Id.run do
  let mut g := g
  let mut acc := 0
  let mut k := 0
  while k < w do
    let (x, g') := g.next
    g := g'
    acc := acc ||| (x.toNat <<< k)
    k := k + 64
  return (acc % 2 ^ w, g)

end VB
