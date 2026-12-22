import VB.Proof.Solve

/-!
# Concatenated blocks (for P7)

Flattening appends the child blocks `f 0, f 1, …` one after another.
`cat f K` is their concatenation and `off f k` the start of block `k`.
-/

namespace VB

def cat {α : Type} (f : Nat → List α) (K : Nat) : List α := (List.range K).flatMap f

def off {α : Type} (f : Nat → List α) (k : Nat) : Nat := ((List.range k).map fun j => (f j).length).sum

theorem off_succ {α : Type} (f : Nat → List α) (k : Nat) : off f (k + 1) = off f k + (f k).length := by
  simp [off, List.range_succ, List.sum_append]

theorem cat_succ {α : Type} (f : Nat → List α) (K : Nat) : cat f (K + 1) = cat f K ++ f K := by
  simp [cat, List.range_succ, List.flatMap_append]

theorem cat_length {α : Type} (f : Nat → List α) (K : Nat) : (cat f K).length = off f K := by
  induction K with
  | zero => simp [cat, off]
  | succ K ih => rw [cat_succ, List.length_append, ih, off_succ]

theorem off_mono {α : Type} (f : Nat → List α) {a b : Nat} (h : a ≤ b) : off f a ≤ off f b := by
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ b ih =>
      by_cases hab : a ≤ b
      · have := ih hab; rw [off_succ]; omega
      · have : a = b + 1 := by omega
        subst this; exact Nat.le_refl _

theorem off_add_le {α : Type} (f : Nat → List α) {k K : Nat} (h : k < K) :
    off f k + (f k).length ≤ off f K := by
  rw [← off_succ]; exact off_mono f h

theorem cat_getElem? {α : Type} (f : Nat → List α) (K : Nat) :
    ∀ k, k < K → ∀ x, x < (f k).length → (cat f K)[off f k + x]? = (f k)[x]? := by
  induction K with
  | zero => intro k hk; omega
  | succ K ih =>
      intro k hk x hx
      rw [cat_succ]
      by_cases hkK : k < K
      · have hlt : off f k + x < (cat f K).length := by
          rw [cat_length]; have := off_add_le f hkK; omega
        rw [List.getElem?_append_left hlt]
        exact ih k hkK x hx
      · have hk' : k = K := by omega
        subst hk'
        have : (cat f k).length ≤ off f k + x := by rw [cat_length]; omega
        rw [List.getElem?_append_right this, cat_length]
        congr 1; omega

/-- A position of the concatenation lies in some block. -/
theorem cat_locate {α : Type} (f : Nat → List α) (K : Nat) :
    ∀ y, y < off f K → ∃ k, k < K ∧ off f k ≤ y ∧ y < off f k + (f k).length := by
  induction K with
  | zero => intro y hy; simp [off] at hy
  | succ K ih =>
      intro y hy
      rw [off_succ] at hy
      by_cases h : y < off f K
      · obtain ⟨k, hk, h1, h2⟩ := ih y h
        exact ⟨k, by omega, h1, h2⟩
      · exact ⟨K, by omega, by omega, by omega⟩

/-- Blocks do not overlap. -/
theorem off_block_disjoint {α : Type} (f : Nat → List α) {k k' : Nat} (h : k < k') :
    off f k + (f k).length ≤ off f k' := by
  rw [← off_succ]; exact off_mono f h

theorem foldl_cat {α β : Type} (f : Nat → List α) (g : β → α → β) (K : Nat) :
    ∀ b, (cat f K).foldl g b = (List.range K).foldl (fun b k => (f k).foldl g b) b := by
  induction K with
  | zero => intro b; rfl
  | succ K ih =>
      intro b
      rw [cat_succ, List.foldl_append, ih, List.range_succ, List.foldl_append]
      rfl

end VB
