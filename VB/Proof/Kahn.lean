-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import VB.Sched

/-!
# Correctness of the Kahn loop (shared by `SchedPerm` and `SchedTopo`)

For any edge list `E` on `[0, n)`, if `kahnRun n E` takes all `n` items then
its queue is a permutation of `[0, n)` in which, for every edge `(p, i)`,
`p` comes before `i`.

The invariant of the loop (`InvG`): the queue is duplicate-free with entries
below `n`; the in-degree of `j` is the number of edges into `j` whose source
is not among the first `hp` queue entries, plus the decrements still pending
(`ex j`); and `j` is queued iff its in-degree is 0.
-/

namespace VB

/-- Bijectivity (as in Mathlib; the core library only has `Injective` and
    `Surjective`). -/
def Bijective {α β : Type} (f : α → β) : Prop :=
  Function.Injective f ∧ Function.Surjective f

theorem Array.getD_of_lt' {α : Type} (a : Array α) (i : Nat) (d : α) (h : i < a.size) :
    a.getD i d = a[i] := by
  simp [Array.getD_eq_getD_getElem?, h]

theorem Array.getD_of_ge {α : Type} (a : Array α) (i : Nat) (d : α) (h : ¬ i < a.size) :
    a.getD i d = d := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt h)]

theorem Array.getD_modify' {α : Type} (a : Array α) (i j : Nat) (f : α → α) (d : α)
    (hi : i < a.size) :
    (a.modify i f).getD j d = if i = j then f (a.getD i d) else a.getD j d := by
  by_cases hj : j < a.size
  · rw [Array.getD_of_lt' _ _ _ (by simpa using hj), Array.getElem_modify]
    by_cases h : i = j
    · subst h; simp [Array.getD_of_lt' a i d hi]
    · simp [h, Array.getD_of_lt' a j d hj]
  · rw [Array.getD_of_ge _ _ _ (by simpa using hj), Array.getD_of_ge _ _ _ hj]
    rw [if_neg (by omega)]

/-! ### Successor lists and in-degrees -/

theorem kahnSucc_fold (E : List (Nat × Nat)) (s : Array (Array Nat))
    (hE : ∀ e ∈ E, e.1 < s.size) (p : Nat) :
    ((E.foldl (fun s e => s.modify e.1 (·.push e.2)) s).getD p #[]).toList =
      (s.getD p #[]).toList ++ E.filterMap (fun e => if e.1 = p then some e.2 else none) := by
  induction E generalizing s with
  | nil => simp
  | cons e E ih =>
      have hs : (s.modify e.1 (·.push e.2)).size = s.size := by simp
      rw [List.foldl_cons, ih _ (fun e' he' => by rw [hs]; exact hE e' (by simp [he']))]
      rw [Array.getD_modify' _ _ _ _ _ (hE e (by simp))]
      by_cases hp : e.1 = p
      · simp [hp]
      · simp [hp]

theorem kahnSucc_spec (n : Nat) (E : List (Nat × Nat)) (hE : ∀ e ∈ E, e.1 < n) (p : Nat) :
    ((kahnSucc n E).getD p #[]).toList =
      E.filterMap (fun e => if e.1 = p then some e.2 else none) := by
  unfold kahnSucc
  rw [kahnSucc_fold E _ (by simpa using hE)]
  by_cases hp : p < n
  · rw [Array.getD_of_lt' _ _ _ (by simpa using hp)]; simp
  · rw [Array.getD_of_ge _ _ _ (by simpa using hp)]; simp

theorem kahnIndeg_fold (E : List (Nat × Nat)) (d : Array Nat)
    (hE : ∀ e ∈ E, e.2 < d.size) (j : Nat) :
    (E.foldl (fun d e => d.modify e.2 (· + 1)) d).getD j 0 =
      d.getD j 0 + E.countP (fun e => e.2 = j) := by
  induction E generalizing d with
  | nil => simp
  | cons e E ih =>
      have hs : (d.modify e.2 (· + 1)).size = d.size := by simp
      rw [List.foldl_cons, ih _ (fun e' he' => by rw [hs]; exact hE e' (by simp [he']))]
      rw [Array.getD_modify' _ _ _ _ _ (hE e (by simp)), List.countP_cons]
      by_cases hj : e.2 = j
      · simp [hj]; omega
      · simp [hj]

theorem kahnIndeg_spec (n : Nat) (E : List (Nat × Nat)) (hE : ∀ e ∈ E, e.2 < n) (j : Nat) :
    (kahnIndeg n E).getD j 0 = E.countP (fun e => e.2 = j) := by
  unfold kahnIndeg
  rw [kahnIndeg_fold E _ (by simpa using hE)]
  by_cases hj : j < n
  · rw [Array.getD_of_lt' _ _ _ (by simpa using hj)]; simp
  · rw [Array.getD_of_ge _ _ _ (by simpa using hj)]; simp

theorem kahnIndeg_size (n : Nat) (E : List (Nat × Nat)) : (kahnIndeg n E).size = n := by
  unfold kahnIndeg
  suffices ∀ d : Array Nat, (E.foldl (fun d e => d.modify e.2 (· + 1)) d).size = d.size by
    rw [this]; simp
  intro d
  induction E generalizing d with
  | nil => rfl
  | cons e E ih => rw [List.foldl_cons, ih]; simp

/-! ### Counting helpers -/

theorem count_filterMap (E : List (Nat × Nat)) (i j : Nat) :
    (E.filterMap (fun e => if e.1 = i then some e.2 else none)).count j =
      E.countP (fun e => e.1 = i ∧ e.2 = j) := by
  induction E with
  | nil => simp
  | cons e E ih =>
      simp only [List.filterMap_cons, List.countP_cons]
      by_cases h1 : e.1 = i
      · by_cases h2 : e.2 = j
        · simp [h1, h2, ih]
        · simp [h1, h2, ih]
      · simp [h1, ih]

/-! ### Subsets of a range -/

theorem nodup_length_le {l l' : List Nat} (hn : l.Nodup) (hs : ∀ x ∈ l, x ∈ l') :
    l.length ≤ l'.length := by
  induction l generalizing l' with
  | nil => simp
  | cons a l ih =>
      have ha : a ∈ l' := hs a (by simp)
      have hl : l.length ≤ (l'.erase a).length := by
        apply ih (List.nodup_cons.mp hn).2
        intro x hx
        rw [List.mem_erase_of_ne]
        · exact hs x (by simp [hx])
        · intro h; subst h; exact (List.nodup_cons.mp hn).1 hx
      rw [List.length_erase_of_mem ha] at hl
      have : 0 < l'.length := List.length_pos_of_mem ha
      simp only [List.length_cons]; omega

theorem nodup_surj {n : Nat} {l : List Nat} (hn : l.Nodup) (hb : ∀ x ∈ l, x < n)
    (hl : l.length = n) : ∀ j, j < n → j ∈ l := by
  intro j hj
  refine Classical.byContradiction fun hjl => ?_
  have := nodup_length_le (l' := (List.range n).erase j) hn (by
    intro x hx
    rw [List.mem_erase_of_ne (by rintro rfl; exact hjl hx)]
    simpa using hb x hx)
  rw [List.length_erase_of_mem (by simpa using hj)] at this
  simp at this
  omega

/-! ### The invariant -/

def InvG (n : Nat) (E : List (Nat × Nat)) (r : Array Nat) (hp : Nat) (d : Array Nat)
    (ex : Nat → Nat) : Prop :=
  r.toList.Nodup ∧ (∀ x ∈ r.toList, x < n) ∧ hp ≤ r.size ∧ d.size = n ∧
  (∀ j, j < n → d.getD j 0 =
    E.countP (fun e => e.2 = j ∧ e.1 ∉ r.toList.take hp) + ex j) ∧
  (∀ j, j < n → (j ∈ r.toList ↔ d.getD j 0 = 0))

def DP (E : List (Nat × Nat)) (r : Array Nat) (h : Nat) : Prop :=
  ∀ k a, k < h → r.toList[k]? = some a → ∀ e ∈ E, e.2 = a → e.1 ∈ r.toList.take k

theorem kahnRelax_inv (n : Nat) (E : List (Nat × Nat)) (hp : Nat) (L : List Nat)
    (hL : ∀ j ∈ L, j < n) :
    ∀ (r d : Array Nat), InvG n E r hp d (fun j => L.count j) →
      InvG n E (L.foldl kahnRelax (r, d)).1 hp (L.foldl kahnRelax (r, d)).2 (fun _ => 0) ∧
      ∃ x, (L.foldl kahnRelax (r, d)).1.toList = r.toList ++ x := by
  induction L with
  | nil =>
      intro r d h
      refine ⟨?_, [], by simp⟩
      obtain ⟨a, b, c, e, f, g⟩ := h
      exact ⟨a, b, c, e, by simpa using f, g⟩
  | cons j L ih =>
      intro r d h
      obtain ⟨hnd, hlt, hhp, hsz, hd, hc⟩ := h
      have hjn : j < n := hL j (by simp)
      have hjd : j < d.size := by omega
      have hdj := hd j hjn
      simp only [List.count_cons_self] at hdj
      have hd' : ∀ j', j' < n → (d.modify j (· - 1)).getD j' 0 =
          E.countP (fun e => e.2 = j' ∧ e.1 ∉ r.toList.take hp) + L.count j' := by
        intro j' hj'
        rw [Array.getD_modify' _ _ _ _ _ hjd]
        by_cases hjj : j = j'
        · subst hjj; rw [if_pos rfl, hdj]; omega
        · rw [if_neg hjj, hd j' hj']
          simp [show ¬ (j = j') from hjj]
      have hsz' : (d.modify j (· - 1)).size = n := by simpa using hsz
      have hget : (d.modify j (· - 1)).getD j 1 = (d.modify j (· - 1)).getD j 0 := by
        rw [Array.getD_of_lt' _ _ _ (by omega), Array.getD_of_lt' _ _ _ (by omega)]
      have hjnot : j ∉ r.toList := by
        intro hm
        have := (hc j hjn).mp hm
        omega
      have hrel : kahnRelax (r, d) j =
          (if (d.modify j (· - 1)).getD j 0 = 0 then r.push j else r, d.modify j (· - 1)) := by
        unfold kahnRelax
        simp only [hget, beq_iff_eq]
        split <;> rfl
      rw [List.foldl_cons, hrel]
      have hinv : InvG n E (if (d.modify j (· - 1)).getD j 0 = 0 then r.push j else r) hp
          (d.modify j (· - 1)) (fun j => L.count j) := by
        split
        · rename_i hz0
          refine ⟨?_, ?_, ?_, hsz', ?_, ?_⟩
          · rw [Array.toList_push]
            refine List.nodup_append.mpr ⟨hnd, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
            intro a ha b hb
            rw [List.mem_singleton] at hb
            subst hb
            intro hab; subst hab; exact hjnot ha
          · intro x hx
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | hx
            · exact hlt x hx
            · subst hx; exact hjn
          · rw [Array.size_push]; omega
          · intro j' hj'
            rw [hd' j' hj', Array.toList_push,
              List.take_append_of_le_length (by simpa using hhp)]
          · intro j' hj'
            rw [Array.toList_push, List.mem_append, List.mem_singleton]
            by_cases hjj : j' = j
            · subst hjj
              constructor
              · intro _; exact hz0
              · intro _; exact Or.inr rfl
            · rw [Array.getD_modify' _ _ _ _ _ hjd, if_neg (Ne.symm hjj)]
              constructor
              · rintro (h | h)
                · exact (hc j' hj').mp h
                · exact absurd h hjj
              · intro h; exact Or.inl ((hc j' hj').mpr h)
        · rename_i hz0
          refine ⟨hnd, hlt, hhp, hsz', fun j' hj' => hd' j' hj', fun j' hj' => ?_⟩
          by_cases hjj : j' = j
          · subst hjj
            constructor
            · intro h; exact absurd h hjnot
            · intro h; exact absurd h hz0
          · rw [Array.getD_modify' _ _ _ _ _ hjd, if_neg (Ne.symm hjj)]; exact hc j' hj'
      obtain ⟨h1, x, hx⟩ := ih (fun j hj => hL j (by simp [hj])) _ _ hinv
      refine ⟨h1, ?_⟩
      by_cases hz : (d.modify j (· - 1)).getD j 0 = 0
      · rw [if_pos hz] at hx ⊢
        exact ⟨j :: x, by rw [hx, Array.toList_push]; simp⟩
      · rw [if_neg hz] at hx ⊢
        exact ⟨x, hx⟩

theorem countP_split (E : List (Nat × Nat)) (A B C : Nat × Nat → Bool)
    (h : ∀ e, A e = true ↔ (B e = true ∨ C e = true)) (hd : ∀ e, ¬ (B e = true ∧ C e = true)) :
    E.countP A = E.countP B + E.countP C := by
  induction E with
  | nil => simp
  | cons e E ih =>
      simp only [List.countP_cons, ih]
      have := h e
      have := hd e
      by_cases hb : B e = true <;> by_cases hc : C e = true <;> simp_all <;> omega

theorem kahnLoop_inv (n : Nat) (E : List (Nat × Nat)) (succ : Array (Array Nat))
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n)
    (hsucc : ∀ p, ((succ.getD p #[]).toList) =
      E.filterMap (fun e => if e.1 = p then some e.2 else none)) :
    ∀ (f : Nat) (r : Array Nat) (h : Nat) (d : Array Nat),
      InvG n E r h d (fun _ => 0) → DP E r h →
      InvG n E (kahnLoop succ f r h d).1 (kahnLoop succ f r h d).2.1 (kahnLoop succ f r h d).2.2
        (fun _ => 0) ∧ DP E (kahnLoop succ f r h d).1 (kahnLoop succ f r h d).2.1 := by
  intro f
  induction f with
  | zero => intro r h d h1 h2; exact ⟨h1, h2⟩
  | succ f ih =>
      intro r h d hI hD
      unfold kahnLoop
      split
      · rename_i hh
        obtain ⟨hnd, hlt, hhp, hsz, hd, hc⟩ := hI
        have hrh : r.toList[h]? = some r[h]! := by
          rw [getElem!_pos r h hh]; simp [hh]
        dsimp only
        generalize hi : r[h]! = i at hrh ⊢
        have him : i ∈ r.toList := List.mem_of_getElem? hrh
        have hin : i < n := hlt i him
        have hnot : i ∉ r.toList.take h := by
          intro hm
          obtain ⟨k, hk, hk2⟩ := List.getElem_of_mem hm
          rw [List.getElem_take] at hk2
          have hkh : k < h := by simp at hk; omega
          have hk3 : k < r.toList.length := by simp at hk ⊢; omega
          have hh3 : h < r.toList.length := by simpa using hh
          have hne := (List.pairwise_iff_getElem.mp hnd) k h hk3 hh3 hkh
          exact hne (by rw [hk2]; exact (List.getElem?_eq_some_iff.mp hrh).2.symm)
        have hdi : d.getD i 0 = 0 := (hc i hin).mp him
        have hzero : ∀ e ∈ E, e.2 = i → e.1 ∈ r.toList.take h := by
          intro e he he2
          have h0 := hd i hin
          rw [hdi] at h0
          dsimp only at h0
          have h1 : E.countP (fun e => decide (e.2 = i ∧ e.1 ∉ r.toList.take h)) = 0 := by omega
          have h2 := List.countP_eq_zero.mp h1 e he
          exact Classical.byContradiction fun hn => h2 (by simp [he2, hn])
        have hL : ∀ j ∈ E.filterMap (fun e => if e.1 = i then some e.2 else none), j < n := by
          intro j hj
          obtain ⟨e, he, hej⟩ := List.mem_filterMap.mp hj
          by_cases h1 : e.1 = i
          · rw [if_pos h1] at hej
            cases hej
            exact (hE e he).2
          · rw [if_neg h1] at hej; cases hej
        have htake : r.toList.take (h + 1) = r.toList.take h ++ [i] := by
          rw [List.take_add_one, hrh]; rfl
        have hstart : InvG n E r (h + 1) d
            (fun j => (E.filterMap (fun e => if e.1 = i then some e.2 else none)).count j) := by
          refine ⟨hnd, hlt, hh, hsz, ?_, hc⟩
          intro j hj
          dsimp only
          rw [count_filterMap, hd j hj]
          dsimp only
          rw [countP_split E (fun e => decide (e.2 = j ∧ e.1 ∉ r.toList.take h))
            (fun e => decide (e.2 = j ∧ e.1 ∉ r.toList.take (h + 1)))
            (fun e => decide (e.1 = i ∧ e.2 = j))]
          · omega
          · intro e
            rw [htake]
            simp only [decide_eq_true_eq, List.mem_append, List.mem_singleton]
            constructor
            · rintro ⟨h1, h2⟩
              by_cases h3 : e.1 = i
              · exact Or.inr ⟨h3, h1⟩
              · exact Or.inl ⟨h1, by
                  rintro (h | h)
                  · exact h2 h
                  · exact h3 h⟩
            · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact ⟨h1, fun h => h2 (Or.inl h)⟩
              · exact ⟨h2, by rw [h1]; exact hnot⟩
          · intro e
            rw [htake]
            simp only [decide_eq_true_eq, List.mem_append, List.mem_singleton]
            rintro ⟨⟨_, h2⟩, h3, _⟩
            exact h2 (Or.inr h3)
        have hstep : kahnStep succ i r d =
            (E.filterMap (fun e => if e.1 = i then some e.2 else none)).foldl kahnRelax (r, d) := by
          unfold kahnStep
          rw [← Array.foldl_toList, hsucc i]
        obtain ⟨hI2, x, hx⟩ := kahnRelax_inv n E (h + 1) _ hL r d hstart
        rw [← hstep] at hI2 hx
        refine ih _ _ _ hI2 ?_
        intro k a hk hka e he he2
        have hrk : r.toList.length = r.size := by simp
        by_cases hkh : k < h
        · have hk2 : (kahnStep succ i r d).1.toList[k]? = r.toList[k]? := by
            rw [hx, List.getElem?_append_left (by omega)]
          rw [hk2] at hka
          have := hD k a hkh hka e he he2
          have hle : k ≤ r.toList.length := by omega
          rw [hx, List.take_append_of_le_length hle]
          exact this
        · have hkh' : k = h := by omega
          subst hkh'
          have hk2 : (kahnStep succ i r d).1.toList[k]? = r.toList[k]? := by
            rw [hx, List.getElem?_append_left (by omega)]
          rw [hk2, hrh] at hka
          cases hka
          have := hzero e he he2
          rw [hx, List.take_append_of_le_length (by omega)]
          exact this
      · exact ⟨⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2⟩, hD⟩

theorem kahnRun_spec (n : Nat) (E : List (Nat × Nat)) (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n)
    (hh : (kahnRun n E).2.1 = n) (hs : (kahnRun n E).1.size = n) :
    (kahnRun n E).1.toList.Nodup ∧ (∀ x ∈ (kahnRun n E).1.toList, x < n) ∧
      ∀ e ∈ E, ∃ a b : Nat, (kahnRun n E).1.toList[a]? = some e.1 ∧
        (kahnRun n E).1.toList[b]? = some e.2 ∧ a < b := by
  have hsucc := kahnSucc_spec n E (fun e he => (hE e he).1)
  have hdeg := kahnIndeg_spec n E (fun e he => (hE e he).2)
  have hinit : InvG n E ((List.range n).filter (fun i => (kahnIndeg n E).getD i 1 == 0)).toArray
      0 (kahnIndeg n E) (fun _ => 0) := by
    refine ⟨?_, ?_, by simp, kahnIndeg_size n E, ?_, ?_⟩
    · exact List.Pairwise.filter _ (List.nodup_range)
    · intro x hx; simp at hx; exact hx.1
    · intro j hj; simp [hdeg j]
    · intro j hj
      simp only [List.mem_filter, List.mem_range, beq_iff_eq]
      rw [Array.getD_of_lt' _ _ _ (by rw [kahnIndeg_size]; exact hj)]
      rw [← Array.getD_of_lt' _ _ 0 (by rw [kahnIndeg_size]; exact hj)]
      simp [hj]
  have hD : DP E ((List.range n).filter (fun i => (kahnIndeg n E).getD i 1 == 0)).toArray 0 :=
    fun k a hk => absurd hk (Nat.not_lt_zero _)
  obtain ⟨⟨hnd, hlt, _, _, hd, hc⟩, hDP⟩ := kahnLoop_inv n E (kahnSucc n E) hE hsucc (n + 1) _ 0 _ hinit hD
  unfold kahnRun at hh hs ⊢
  dsimp only at hh hs ⊢
  refine ⟨hnd, hlt, ?_⟩
  intro e he
  have hsurj := nodup_surj hnd hlt (by simpa using hs)
  obtain ⟨b, hb⟩ := List.mem_iff_getElem?.mp (hsurj e.2 (hE e he).2)
  have hlen := hs
  rw [← Array.length_toList] at hlen
  have hbn : b < n := by
    have := (List.getElem?_eq_some_iff.mp hb).1; omega
  have := hDP b e.2 (by omega) hb e he rfl
  obtain ⟨a, ha⟩ := List.mem_iff_getElem?.mp this
  rw [List.getElem?_take] at ha
  split at ha
  · rename_i hab
    exact ⟨a, b, ha, hb, hab⟩
  · cases ha

end VB
