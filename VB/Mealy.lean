-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

/-!
# Synchronous Mealy machines and their equivalence

The meaning of a VB module (`VB.Module.den`). A machine has a state type,
a set of initial states, an output function and a next-state function, both
of the current state and the cycle's input.

`Equiv M N` holds when some relation `R` between states is a bisimulation
(`Bisim`: related states give equal outputs on every input and step to
related states) and relates every initial state of either machine to some
initial state of the other.
-/

namespace VB

structure Mealy (I O : Type) where
  S : Type
  init : S → Prop
  out : S → I → O
  next : S → I → S

namespace Mealy

variable {I O : Type}

/-- The machine with one state and a constant output. -/
def const (o : O) : Mealy I O where
  S := Unit
  init _ := True
  out _ _ := o
  next _ _ := ()

/-- The state after a sequence of inputs. -/
def run (M : Mealy I O) (s : M.S) : List I → M.S
  | [] => s
  | i :: is => M.run (M.next s i) is

/-- The outputs along a sequence of inputs. -/
def outs (M : Mealy I O) (s : M.S) : List I → List O
  | [] => []
  | i :: is => M.out s i :: M.outs (M.next s i) is

@[simp] theorem run_nil (M : Mealy I O) (s : M.S) : M.run s [] = s := rfl
@[simp] theorem run_cons (M : Mealy I O) (s : M.S) (i : I) (is : List I) :
    M.run s (i :: is) = M.run (M.next s i) is := rfl

theorem run_append (M : Mealy I O) (s : M.S) (is js : List I) :
    M.run s (is ++ js) = M.run (M.run s is) js := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih => exact ih _

theorem run_concat (M : Mealy I O) (s : M.S) (is : List I) (i : I) :
    M.run s (is ++ [i]) = M.next (M.run s is) i := by
  rw [run_append]; rfl

theorem outs_length (M : Mealy I O) (s : M.S) (is : List I) : (M.outs s is).length = is.length := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih => simp [outs, ih]

theorem outs_append (M : Mealy I O) (s : M.S) (is js : List I) :
    M.outs s (is ++ js) = M.outs s is ++ M.outs (M.run s is) js := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih => simp [outs, ih, run]

/-- The output in the cycle after the inputs `is`. -/
theorem outs_getLast (M : Mealy I O) (s : M.S) (is : List I) (i : I) :
    M.outs s (is ++ [i]) = M.outs s is ++ [M.out (M.run s is) i] := by
  rw [outs_append]; rfl

/-- `R` is a bisimulation between `M` and `N`. -/
def Bisim (M N : Mealy I O) (R : M.S → N.S → Prop) : Prop :=
  ∀ s t, R s t → ∀ i, M.out s i = N.out t i ∧ R (M.next s i) (N.next t i)

/-- Equivalence: a bisimulation relating the initial states both ways. -/
def Equiv (M N : Mealy I O) : Prop :=
  ∃ R : M.S → N.S → Prop, Bisim M N R ∧
    (∀ s, M.init s → ∃ t, N.init t ∧ R s t) ∧
    (∀ t, N.init t → ∃ s, M.init s ∧ R s t)

theorem Bisim.run {M N : Mealy I O} {R : M.S → N.S → Prop} (h : Bisim M N R) :
    ∀ (is : List I) s t, R s t → R (M.run s is) (N.run t is)
  | [], _, _, hr => hr
  | i :: is, s, t, hr => h.run is _ _ (h s t hr i).2

theorem Bisim.outs {M N : Mealy I O} {R : M.S → N.S → Prop} (h : Bisim M N R) :
    ∀ (is : List I) s t, R s t → M.outs s is = N.outs t is
  | [], _, _, _ => rfl
  | i :: is, s, t, hr => by
      simp only [Mealy.outs, (h s t hr i).1, h.outs is _ _ (h s t hr i).2]

/-- Equivalent machines have the same output traces from initial states. -/
theorem Equiv.traces {M N : Mealy I O} (h : Equiv M N) (s : M.S) (hs : M.init s) :
    ∃ t, N.init t ∧ ∀ is, M.outs s is = N.outs t is := by
  obtain ⟨R, hb, hi, _⟩ := h
  obtain ⟨t, ht, hr⟩ := hi s hs
  exact ⟨t, ht, fun is => hb.outs is s t hr⟩

theorem Equiv.refl (M : Mealy I O) : Equiv M M :=
  ⟨Eq, fun s t h i => by subst h; exact ⟨rfl, rfl⟩,
    fun s hs => ⟨s, hs, rfl⟩, fun t ht => ⟨t, ht, rfl⟩⟩

theorem Equiv.symm {M N : Mealy I O} (h : Equiv M N) : Equiv N M := by
  obtain ⟨R, hb, h1, h2⟩ := h
  refine ⟨fun t s => R s t, fun t s hr i => ?_, fun t ht => ?_, fun s hs => ?_⟩
  · exact ⟨(hb s t hr i).1.symm, (hb s t hr i).2⟩
  · obtain ⟨s, hs, hr⟩ := h2 t ht; exact ⟨s, hs, hr⟩
  · obtain ⟨t, ht, hr⟩ := h1 s hs; exact ⟨t, ht, hr⟩

theorem Equiv.trans {M N P : Mealy I O} (h₁ : Equiv M N) (h₂ : Equiv N P) : Equiv M P := by
  obtain ⟨R, hb, a1, a2⟩ := h₁
  obtain ⟨Q, hq, b1, b2⟩ := h₂
  refine ⟨fun s u => ∃ t, R s t ∧ Q t u, ?_, ?_, ?_⟩
  · rintro s u ⟨t, hr, hq'⟩ i
    exact ⟨(hb s t hr i).1.trans (hq t u hq' i).1, _, (hb s t hr i).2, (hq t u hq' i).2⟩
  · intro s hs
    obtain ⟨t, ht, hr⟩ := a1 s hs
    obtain ⟨u, hu, hq'⟩ := b1 t ht
    exact ⟨u, hu, t, hr, hq'⟩
  · intro u hu
    obtain ⟨t, ht, hq'⟩ := b2 u hu
    obtain ⟨s, hs, hr⟩ := a2 t ht
    exact ⟨s, hs, t, hr, hq'⟩

/-- A state map that commutes with the machines is a bisimulation
    (a functional simulation that is onto the initial states). -/
theorem Equiv.of_map {M N : Mealy I O} (f : M.S → N.S)
    (hout : ∀ s i, M.out s i = N.out (f s) i)
    (hnext : ∀ s i, f (M.next s i) = N.next (f s) i)
    (hinit : ∀ s, M.init s → N.init (f s))
    (hinit' : ∀ t, N.init t → ∃ s, M.init s ∧ f s = t) : Equiv M N := by
  refine ⟨fun s t => f s = t, ?_, fun s hs => ⟨f s, hinit s hs, rfl⟩, hinit'⟩
  intro s t h i
  subst h
  exact ⟨hout s i, hnext s i⟩

/-- Same state type, same initial states, same output and next-state
    functions: the `sameState` case, where equivalence reduces to equality
    of the combinational functions (dischargeable by `bv_decide` on the
    bit-vector pieces). -/
theorem Equiv.sameState {S : Type} (init : S → Prop) (o₁ o₂ : S → I → O) (n₁ n₂ : S → I → S)
    (ho : ∀ s i, o₁ s i = o₂ s i) (hn : ∀ s i, n₁ s i = n₂ s i) :
    Equiv (⟨S, init, o₁, n₁⟩ : Mealy I O) ⟨S, init, o₂, n₂⟩ :=
  Equiv.of_map (M := ⟨S, init, o₁, n₁⟩) (N := ⟨S, init, o₂, n₂⟩) id ho hn
    (fun _ h => h) (fun t ht => ⟨t, ht, rfl⟩)

end Mealy
end VB
