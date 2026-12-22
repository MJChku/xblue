-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import VB.Proof.Kahn

/-!
# P2 `SchedPerm`: the schedule is a permutation

`schedule m kd = .ok c` means `c` lists the items of `m.comb` in some order
(each exactly once). The order is exposed as `schedule_ok`: the queue of
`kahnRun` over the dependency edges of `m`.
-/

namespace VB

theorem schedEdges_lt (m : Module) (kd : Nat → Nat → Array Nat) :
    ∀ e ∈ schedEdges m kd, e.1 < m.comb.size ∧ e.2 < m.comb.size := by
  intro e he
  unfold schedEdges at he
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap] at he
  obtain ⟨i, hi, x, _, p, _, hp⟩ := he
  by_cases h : (p != i && decide (p < m.comb.size)) = true
  · rw [if_pos h] at hp
    cases hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.2, hi⟩
  · rw [if_neg h] at hp; cases hp

/-- What a successful schedule is: the items taken in the order of a queue
    `ready` that is a duplicate-free list of all item indices, with every
    dependency edge pointing forward. -/
theorem schedule_ok (m : Module) (kd : Nat → Nat → Array Nat) (c : Array CombItem)
    (h : schedule m kd = .ok c) :
    ∃ ready : Array Nat, ready.size = m.comb.size ∧ ready.toList.Nodup ∧
      (∀ x ∈ ready.toList, x < m.comb.size) ∧
      (∀ e ∈ schedEdges m kd, ∃ a b : Nat, ready.toList[a]? = some e.1 ∧
        ready.toList[b]? = some e.2 ∧ a < b) ∧
      c = ready.map (fun i => m.comb[i]!) := by
  unfold schedule at h
  have hr := kahnRun_spec m.comb.size (schedEdges m kd) (schedEdges_lt m kd)
  dsimp only at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    have := hr hc.1 hc.2
    cases h
    exact ⟨_, hc.2, this.1, this.2.1, this.2.2, rfl⟩
  · cases h

theorem schedule_perm (m : Module) (kd : Nat → Nat → Array Nat) (c : Array CombItem) :
    schedule m kd = .ok c → c.size = m.comb.size ∧
      ∃ σ : Fin c.size → Fin m.comb.size, Bijective σ ∧ ∀ i, c[i] = m.comb[σ i] := by
  intro h
  obtain ⟨ready, hsz, hnd, hlt, _, rfl⟩ := schedule_ok m kd c h
  have hcs : (ready.map (fun i => m.comb[i]!)).size = m.comb.size := by simpa using hsz
  refine ⟨hcs, ?_⟩
  have hl : ready.toList.length = m.comb.size := by simpa using hsz
  have hrs : ∀ i : Fin (ready.map (fun i => m.comb[i]!)).size, i.1 < ready.size := fun i => by
    have := i.2; simpa using this
  let σ : Fin (ready.map (fun i => m.comb[i]!)).size → Fin m.comb.size := fun i =>
    ⟨ready[i.1]'(hrs i), hlt _ (by simp)⟩
  refine ⟨σ, ⟨?_, ?_⟩, fun i => ?_⟩
  · intro a b hab
    apply Fin.ext
    by_cases hlt' : a.1 < b.1
    · have := (List.pairwise_iff_getElem.mp hnd) a.1 b.1 (by simpa using hrs a) (by simpa using hrs b) hlt'
      exact absurd (Fin.mk.inj hab) this
    · by_cases hlt'' : b.1 < a.1
      · have := (List.pairwise_iff_getElem.mp hnd) b.1 a.1 (by simpa using hrs b) (by simpa using hrs a) hlt''
        exact absurd (Fin.mk.inj hab).symm this
      · omega
  · intro j
    have hs := nodup_surj hnd hlt hl j.1 j.2
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hs
    have hk' := (List.getElem?_eq_some_iff.mp hk)
    have hkc : k < (ready.map (fun i => m.comb[i]!)).size := by
      rw [hcs]; have := hk'.1; omega
    refine ⟨⟨k, hkc⟩, Fin.ext ?_⟩
    show ready[k]'(hrs ⟨k, hkc⟩) = j.1
    have := hk'.2
    simpa using this
  · have : ready[i.1]'(hrs i) < m.comb.size := hlt _ (by simp)
    show (ready.map (fun i => m.comb[i]!))[i.1] = m.comb[ready[i.1]'(hrs i)]
    rw [Array.getElem_map, getElem!_pos m.comb _ this]

end VB
