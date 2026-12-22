import XBlue.Reasoning.Interface
/-! Ownership of native arrays. `ArrayAgree` observes pending edge contents;
`ArrayReadAgree` observes the frozen contents used by expressions this cycle.
Committing an edge connects the two. Scalar ownership remains unchanged. -/
namespace XBlue
variable {S : Sig}

def ArrayAgree (own : Nat → Bool) (s t : State S) : Prop :=
  ∀ shape (m : Mem S.arrs shape), own m.idx → s.next.get m = t.next.get m

def ArrayReadAgree (own : Nat → Bool) (s t : State S) : Prop :=
  ∀ shape (m : Mem S.arrs shape), own m.idx → s.arrs.get m = t.arrs.get m

def ArrayWrite.Outside (own : Nat → Bool) (wr : ArrayWrite S) : Prop :=
  ∀ i, own i → wr.dst.idx ≠ i

def ArrayWrite.Inside (own : Nat → Bool) (wr : ArrayWrite S) : Prop := own wr.dst.idx

/-- Edge transition for method-level clients. `Design.cycle` clients instead
pass the returned `next` as the next cycle's array argument. -/
def State.commitArrays (s : State S) : State S := { s with arrs := s.next }

theorem ArrayAgree.commit {own : Nat → Bool} {s t : State S} (h : ArrayAgree own s t) :
    ArrayReadAgree own s.commitArrays t.commitArrays := h

theorem ArrayAgree.refl (own : Nat → Bool) (s : State S) : ArrayAgree own s s := fun _ _ _ => rfl

theorem writesIf_next (c : Bool) (pre : State S) (inp : Env S.inps)
    (ws : List (Write S)) (t : State S) : (writesIf c pre inp ws t).next = t.next := by
  induction ws generalizing t with
  | nil => rfl
  | cons wr ws ih => rw [writesIf, ih]; cases wr.dst <;> rfl

theorem writesIf_arrs (c : Bool) (pre : State S) (inp : Env S.inps)
    (ws : List (Write S)) (t : State S) : (writesIf c pre inp ws t).arrs = t.arrs := by
  induction ws generalizing t with
  | nil => rfl
  | cons wr ws ih => rw [writesIf, ih]; cases wr.dst <;> rfl

theorem Action.step_arrs (a : Action S) (inp : Env S.inps) (s : State S) :
    (a.step inp s).arrs = s.arrs := by simp [Action.step, writesIf_arrs]

theorem Sched.run_arrs (sc : Sched S) (inp : Env S.inps) (s : State S) :
    (sc.run inp s).arrs = s.arrs := by
  induction sc generalizing s with
  | skip => rfl
  | rule n a => exact a.step_arrs inp s
  | seq a b ha hb => simp only [Sched.run, hb, ha]
  | par a b ha hb => exact ha s

theorem arrayWritesIf_next_congr (c : Bool) (pre : State S) (inp : Env S.inps)
    (ws : List (ArrayWrite S)) (s t : State S) (h : s.next = t.next) :
    (arrayWritesIf c pre inp ws s).next = (arrayWritesIf c pre inp ws t).next := by
  induction ws generalizing s t with
  | nil => exact h
  | cons wr ws ih => exact ih _ _ (by simp only [ArrayWrite.apply, h])

theorem Action.step_next (a : Action S) (inp : Env S.inps) (s : State S) :
    (a.step inp s).next = (arrayWritesIf (a.fires inp s) s inp a.arrayWrites s).next := by
  exact arrayWritesIf_next_congr _ _ _ _ _ _ (writesIf_next _ _ _ _ _)

theorem ArrayAgree.apply {own : Nat → Bool} {s t : State S} (h : ArrayAgree own s t)
    (wr : ArrayWrite S) (c : Bool) (pre : State S) (inp : Env S.inps) :
    ArrayAgree own (wr.apply c pre inp s) (wr.apply c pre inp t) := by
  intro shape m hm
  by_cases hi : wr.dst.idx = m.idx
  · obtain ⟨he, hh⟩ := Mem.eq_of_idx wr.dst m hi
    cases he; cases hh
    simp only [ArrayWrite.apply, HList.get_set_same, h _ _ hm]
  · simp only [ArrayWrite.apply, HList.get_set_ne _ _ _ _ hi]
    exact h _ _ hm

theorem arrayWritesIf_agree (own : Nat → Bool) (c : Bool) (pre : State S) (inp : Env S.inps)
    (ws : List (ArrayWrite S)) (s t : State S) (h : ArrayAgree own s t) :
    ArrayAgree own (arrayWritesIf c pre inp ws s) (arrayWritesIf c pre inp ws t) := by
  induction ws generalizing s t with
  | nil => exact h
  | cons wr ws ih => exact ih _ _ (h.apply wr c pre inp)

theorem arrayWritesIf_outside (own : Nat → Bool) (c : Bool) (pre : State S) (inp : Env S.inps)
    (ws : List (ArrayWrite S)) (t : State S) (h : ∀ wr ∈ ws, wr.Outside own) :
    ArrayAgree own (arrayWritesIf c pre inp ws t) t := by
  induction ws generalizing t with
  | nil => exact ArrayAgree.refl own t
  | cons wr ws ih =>
    intro shape m hm
    have ht := ih (wr.apply c pre inp t) (fun x hx => h x (List.mem_cons_of_mem _ hx)) shape m hm
    exact ht.trans (HList.get_set_ne _ _ _ _ (h wr List.mem_cons_self _ hm))

theorem arrayWritesIf_append (c : Bool) (pre : State S) (inp : Env S.inps)
    (xs ys : List (ArrayWrite S)) (t : State S) :
    arrayWritesIf c pre inp (xs ++ ys) t = arrayWritesIf c pre inp ys (arrayWritesIf c pre inp xs t) := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih => exact ih _

/-- A called method retains its owned pending arrays despite unrelated sibling
work. Both actions' arguments are sampled in the same prestate. -/
theorem array_step_both_left (own : Nat → Bool) (a b : Action S) (inp : Env S.inps) (s : State S)
    (hb : ∀ wr ∈ b.arrayWrites, wr.Outside own) :
    ArrayAgree own ((a.both b).step inp s)
      (arrayWritesIf ((a.both b).fires inp s) s inp a.arrayWrites s) := by
  intro shape m hm
  rw [Action.step_next]
  change (arrayWritesIf _ s inp (a.arrayWrites ++ b.arrayWrites) s).next.get m = _
  rw [arrayWritesIf_append]
  exact arrayWritesIf_outside own _ _ _ _ _ hb shape m hm

theorem array_step_both_right (own : Nat → Bool) (a b : Action S) (inp : Env S.inps) (s : State S)
    (hb : ∀ wr ∈ b.arrayWrites, wr.Outside own) :
    ArrayAgree own ((b.both a).step inp s)
      (arrayWritesIf ((b.both a).fires inp s) s inp a.arrayWrites s) := by
  intro shape m hm
  rw [Action.step_next]
  change (arrayWritesIf _ s inp (b.arrayWrites ++ a.arrayWrites) s).next.get m = _
  rw [arrayWritesIf_append]
  exact arrayWritesIf_agree own _ s inp a.arrayWrites _ s
    (arrayWritesIf_outside own _ s inp b.arrayWrites s hb) shape m hm

theorem array_step_outside (own : Nat → Bool) (a : Action S) (inp : Env S.inps) (s : State S)
    (h : ∀ wr ∈ a.arrayWrites, wr.Outside own) : ArrayAgree own (a.step inp s) s := by
  intro shape m hm
  rw [Action.step_next]
  exact arrayWritesIf_outside own _ _ _ _ _ h shape m hm

/-- A component owns both control registers and payload arrays. -/
structure Ownership where
  registers : Nat → Bool
  arrays : Nat → Bool

def OwnedAgree (own : Ownership) (s t : State S) : Prop :=
  Agree own.registers s t ∧ ArrayReadAgree own.arrays s t ∧ ArrayAgree own.arrays s t

theorem owned_step_both_left (own : Ownership) (a b : Action S) (inp : Env S.inps) (s : State S)
    (registers : ∀ wr ∈ b.writes, wr.Outside own.registers)
    (arrays : ∀ wr ∈ b.arrayWrites, wr.Outside own.arrays)
    (fire : (a.both b).fires inp s = a.fires inp s) :
    OwnedAgree own ((a.both b).step inp s) (a.step inp s) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := step_both_left own.registers a b inp s registers
    rw [fire] at h
    exact h
  · intro shape m hm
    rw [Action.step_arrs, Action.step_arrs]
  · intro shape m hm
    have h := array_step_both_left own.arrays a b inp s arrays shape m hm
    rw [fire] at h
    rw [Action.step_next a]
    exact h

theorem owned_step_both_right (own : Ownership) (a b : Action S) (inp : Env S.inps) (s : State S)
    (registers : ∀ wr ∈ b.writes, wr.Outside own.registers)
    (arrays : ∀ wr ∈ b.arrayWrites, wr.Outside own.arrays)
    (fire : (b.both a).fires inp s = a.fires inp s) :
    OwnedAgree own ((b.both a).step inp s) (a.step inp s) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := step_both_right own.registers a b inp s registers
    rw [fire] at h
    exact h
  · intro shape m hm
    rw [Action.step_arrs, Action.step_arrs]
  · intro shape m hm
    have h := array_step_both_right own.arrays a b inp s arrays shape m hm
    rw [fire] at h
    rw [Action.step_next a]
    exact h

theorem OwnedAgree.commit {own : Ownership} {s t : State S} (h : OwnedAgree own s t) :
    OwnedAgree own s.commitArrays t.commitArrays := ⟨h.1, h.2.2, h.2.2⟩

end XBlue
