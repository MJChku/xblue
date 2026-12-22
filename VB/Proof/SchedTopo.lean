-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import VB.Proof.SchedPerm

/-!
# P3 `SchedTopo`: the schedule is topological

If item `a` reads a variable item `b` writes, `b` comes before `a` in a
successful schedule.
-/

namespace VB

def CombItem.dependsOn (m : Module) (kd : Nat → Nat → Array Nat) (a b : CombItem) : Prop :=
  ∃ x, x ∈ a.readsWith m kd ∧ x ∈ b.writes

/-! ### Every written variable has a writer slot -/

theorem foldl_max_inner (ws : List Nat) (b : Nat) :
    b ≤ ws.foldl (fun b x => max b (x + 1)) b ∧
      ∀ x ∈ ws, x + 1 ≤ ws.foldl (fun b x => max b (x + 1)) b := by
  induction ws generalizing b with
  | nil => simp
  | cons y ws ih =>
      rw [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (max b (y + 1))
      refine ⟨by omega, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact h2 x hx

theorem foldl_max_outer (L : List CombItem) (b : Nat) :
    b ≤ L.foldl (fun b it => it.writes.foldl (fun b x => max b (x + 1)) b) b ∧
      ∀ it ∈ L, ∀ x ∈ it.writes,
        x + 1 ≤ L.foldl (fun b it => it.writes.foldl (fun b x => max b (x + 1)) b) b := by
  induction L generalizing b with
  | nil => simp
  | cons it L ih =>
      rw [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (it.writes.foldl (fun b x => max b (x + 1)) b)
      obtain ⟨g1, g2⟩ := foldl_max_inner it.writes b
      refine ⟨by omega, ?_⟩
      intro it' hit' x hx
      rcases List.mem_cons.mp hit' with rfl | hit'
      · exact Nat.le_trans (g2 x hx) h1
      · exact h2 it' hit' x hx

theorem writerBound_lt (m : Module) (i : Nat) (hi : i < m.comb.size) (x : Nat)
    (hx : x ∈ (m.comb[i]!).writes) : x < writerBound m := by
  unfold writerBound
  rw [← Array.foldl_toList]
  have := (foldl_max_outer m.comb.toList m.vars.size).2 (m.comb[i]!)
    (by rw [getElem!_pos m.comb i hi]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hi)) x hx
  exact this

/-! ### Writers are complete -/

theorem writers_inner (i : Nat) (ws : List Nat) :
    ∀ w : Array (Array Nat), (∀ x ∈ ws, x < w.size) →
      (ws.foldl (fun w x => w.modify x (·.push i)) w).size = w.size ∧
      (∀ x ∈ ws, i ∈ ((ws.foldl (fun w x => w.modify x (·.push i)) w).getD x #[]).toList) ∧
      (∀ x' i', i' ∈ (w.getD x' #[]).toList →
        i' ∈ ((ws.foldl (fun w x => w.modify x (·.push i)) w).getD x' #[]).toList) := by
  induction ws with
  | nil => intro w _; exact ⟨rfl, by simp, fun _ _ h => h⟩
  | cons y ws ih =>
      intro w hb
      have hy : y < w.size := hb y (by simp)
      have hs1 : (w.modify y (·.push i)).size = w.size := by simp
      obtain ⟨h1, h2, h3⟩ := ih (w.modify y (·.push i))
        (fun x hx => by rw [hs1]; exact hb x (by simp [hx]))
      rw [List.foldl_cons]
      refine ⟨by rw [h1, hs1], ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · apply h3
          rw [Array.getD_modify' _ _ _ _ _ hy, if_pos rfl]
          simp
        · exact h2 x hx
      · intro x' i' hi'
        apply h3
        rw [Array.getD_modify' _ _ _ _ _ hy]
        split
        · rename_i hyx
          subst hyx
          rw [Array.getD_of_lt' _ _ _ hy] at hi'
          rw [Array.toList_push]
          exact List.mem_append_left _ hi'
        · exact hi'

theorem writers_outer (wr : Nat → List Nat) (I : List Nat) :
    ∀ w : Array (Array Nat), (∀ i ∈ I, ∀ x ∈ wr i, x < w.size) →
      (I.foldl (fun w i => (wr i).foldl (fun w x => w.modify x (·.push i)) w) w).size = w.size ∧
      (∀ i ∈ I, ∀ x ∈ wr i,
        i ∈ ((I.foldl (fun w i => (wr i).foldl (fun w x => w.modify x (·.push i)) w) w).getD x #[]).toList) ∧
      (∀ x' i', i' ∈ (w.getD x' #[]).toList →
        i' ∈ ((I.foldl (fun w i => (wr i).foldl (fun w x => w.modify x (·.push i)) w) w).getD x' #[]).toList) := by
  induction I with
  | nil => intro w _; exact ⟨rfl, by simp, fun _ _ h => h⟩
  | cons i I ih =>
      intro w hb
      obtain ⟨a1, a2, a3⟩ := writers_inner i (wr i) w (hb i (by simp))
      obtain ⟨h1, h2⟩ := ih ((wr i).foldl (fun w x => w.modify x (·.push i)) w)
        (fun i' hi' x hx => by rw [a1]; exact hb i' (by simp [hi']) x hx)
      rw [List.foldl_cons]
      obtain ⟨h2a, h2b⟩ := h2
      refine ⟨by rw [h1, a1], ?_, fun x' i' hi' => h2b x' i' (a3 x' i' hi')⟩
      intro i' hi' x hx
      rcases List.mem_cons.mp hi' with rfl | hi'
      · exact h2b x i' (a2 x hx)
      · exact h2a i' hi' x hx

theorem schedWriters_complete (m : Module) (i : Nat) (hi : i < m.comb.size) (x : Nat)
    (hx : x ∈ (m.comb[i]!).writes) : i ∈ ((schedWriters m).getD x #[]).toList := by
  unfold schedWriters
  have := (writers_outer (fun i => (m.comb[i]!).writes) (List.range m.comb.size)
    (Array.replicate (writerBound m) #[]) (by
      intro i hi x hx
      rw [Array.size_replicate]
      exact writerBound_lt m i (by simpa using hi) x hx)).2.1 i (by simpa using hi) x hx
  exact this

theorem mem_eraseDups_aux (x : Nat) : ∀ (n : Nat) (L : List Nat), L.length ≤ n → x ∈ L →
    x ∈ L.eraseDups := by
  intro n
  induction n with
  | zero => intro L hl hx; cases L with
    | nil => cases hx
    | cons => simp at hl
  | succ n ih =>
      intro L hl hx
      cases L with
      | nil => cases hx
      | cons a L =>
          rw [List.eraseDups_cons]
          by_cases hxa : x = a
          · subst hxa; simp
          · have hxL : x ∈ L := by
              rcases List.mem_cons.mp hx with h | h
              · exact absurd h hxa
              · exact h
            apply List.mem_cons_of_mem
            apply ih
            · exact Nat.le_trans (List.length_filter_le _ _) (by simpa using hl)
            · rw [List.mem_filter]
              exact ⟨hxL, by simpa using hxa⟩

theorem mem_eraseDups (x : Nat) (L : List Nat) (hx : x ∈ L) : x ∈ L.eraseDups :=
  mem_eraseDups_aux x L.length L (Nat.le_refl _) hx

/-- A dependency between two distinct items is an edge of the graph. -/
theorem schedEdges_complete (m : Module) (kd : Nat → Nat → Array Nat) (a b : Nat)
    (ha : a < m.comb.size) (hb : b < m.comb.size) (hab : a ≠ b)
    (h : (m.comb[a]!).dependsOn m kd (m.comb[b]!)) : (b, a) ∈ schedEdges m kd := by
  obtain ⟨x, hxr, hxw⟩ := h
  unfold schedEdges
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap]
  refine ⟨a, ha, x, mem_eraseDups x _ hxr, b, ?_, ?_⟩
  · exact schedWriters_complete m b hb x hxw
  · have : (b != a && decide (b < m.comb.size)) = true := by simp [Ne.symm hab, hb]
    rw [if_pos this]

theorem schedule_topo (m : Module) (kd : Nat → Nat → Array Nat) (c : Array CombItem) :
    schedule m kd = .ok c → ∀ i j (hi : i < c.size) (hj : j < c.size), i ≠ j →
      c[i].dependsOn m kd c[j] → j < i := by
  intro h i j hi hj hij hdep
  obtain ⟨ready, hsz, hnd, hlt, hE, rfl⟩ := schedule_ok m kd c h
  have hi' : i < ready.size := by simpa using hi
  have hj' : j < ready.size := by simpa using hj
  have hci : (ready.map (fun i => m.comb[i]!))[i] = m.comb[ready[i]]! := by simp
  have hcj : (ready.map (fun i => m.comb[i]!))[j] = m.comb[ready[j]]! := by simp
  rw [hci, hcj] at hdep
  have hlti : ready[i] < m.comb.size := hlt _ (by simp)
  have hltj : ready[j] < m.comb.size := hlt _ (by simp)
  have hne : ready[i] ≠ ready[j] := by
    intro heq
    rcases Nat.lt_or_gt_of_ne hij with h1 | h1
    · exact (List.pairwise_iff_getElem.mp hnd) i j (by simpa using hi') (by simpa using hj') h1 heq
    · exact (List.pairwise_iff_getElem.mp hnd) j i (by simpa using hj') (by simpa using hi') h1 heq.symm
  obtain ⟨p, q, hp, hq, hpq⟩ := hE _ (schedEdges_complete m kd _ _ hlti hltj hne hdep)
  -- edge (ready[j], ready[i]): positions p < q with ready[p] = ready[j], ready[q] = ready[i]
  have hpj : p = j := by
    have hp1 := List.getElem?_eq_some_iff.mp hp
    obtain ⟨hp1a, hp1b⟩ := hp1
    by_cases hh : p = j
    · exact hh
    · exfalso
      rcases Nat.lt_or_gt_of_ne hh with h1 | h1
      · exact (List.pairwise_iff_getElem.mp hnd) p j hp1a (by simpa using hj') h1 (by simpa using hp1b)
      · exact (List.pairwise_iff_getElem.mp hnd) j p (by simpa using hj') hp1a h1 (by simpa using hp1b.symm)
  have hqi : q = i := by
    have hq1 := List.getElem?_eq_some_iff.mp hq
    obtain ⟨hq1a, hq1b⟩ := hq1
    by_cases hh : q = i
    · exact hh
    · exfalso
      rcases Nat.lt_or_gt_of_ne hh with h1 | h1
      · exact (List.pairwise_iff_getElem.mp hnd) q i hq1a (by simpa using hi') h1 (by simpa using hq1b)
      · exact (List.pairwise_iff_getElem.mp hnd) i q (by simpa using hi') hq1a h1 (by simpa using hq1b.symm)
  omega

end VB
