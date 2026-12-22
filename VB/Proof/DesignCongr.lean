-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import VB.Theory

/-!
# P8 `DesignCongr`: congruence at design level

Replacing one module of a design by an equivalent one (same name) gives an
equivalent hierarchy. The statement of `VB/PLAN.md` is corrected in two
places (see `den_replace`): `d` must define `c`, and the modules `m` ranged
over must be `c` itself when they carry its name.
-/

namespace VB
open Mealy

theorem Design.find?_name (d : Design) (n : String) (c : Module) (h : d.find? n = some c) :
    c.name = n := by
  unfold Design.find? at h
  have := Array.find?_some h
  simpa using this

/-- `d'` is `d` with module `c` replaced by `c'`. -/
theorem Design.den_replace (d d' : Design) (c c' : Module) (n : Nat)
    (hd : d.find? c.name = some c)
    (hrep : ∀ name, d'.find? name = if name = c.name then some c' else d.find? name)
    (hc : ∀ k ≤ n, Mealy.Equiv (d.den k c) (d'.den k c')) :
    ∀ m, (m.name = c.name → m = c) →
      Mealy.Equiv (d.den n m) (d'.den n (if m.name = c.name then c' else m)) := by
  induction n with
  | zero =>
      intro m hm
      by_cases h : m.name = c.name
      · rw [if_pos h, hm h]; exact hc 0 (Nat.le_refl _)
      · rw [if_neg h]; exact Equiv.refl _
  | succ n ih =>
      intro m hm
      by_cases h : m.name = c.name
      · rw [if_pos h, hm h]; exact hc (n + 1) (Nat.le_refl _)
      · rw [if_neg h]
        refine Module.den_congr m _ _ (fun k => ?_)
        generalize hname : (m.insts[k]).module = name
        by_cases hn : name = c.name
        · have e1 : d.find? name = some c := by rw [hn]; exact hd
          have e2 : d'.find? name = some c' := by rw [hrep, if_pos hn]
          simp only [e1, e2]
          exact hc n (Nat.le_succ _)
        · have e2 : d'.find? name = d.find? name := by rw [hrep, if_neg hn]
          rw [e2]
          cases he : d.find? name with
          | none => exact Equiv.refl _
          | some c₂ =>
              have hn2 : c₂.name = name := Design.find?_name d name c₂ he
              have := ih (fun k hk => hc k (Nat.le_succ_of_le hk)) c₂ (fun h2 => absurd (hn2 ▸ h2) hn)
              rw [if_neg (by rw [hn2]; exact hn)] at this
              exact this

end VB
