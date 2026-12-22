import VB.Theory

/-!
# V3/V5: ports and resets

* `Mealy.pre`/`Mealy.post` change a machine's input/output type; `Equiv` is
  preserved (`Equiv.pre`, `Equiv.post`).
* `reindex`, `PortEquiv`: a machine on port arrays, viewed through a port
  matching (a permutation, possibly dropping unused inputs/outputs), is
  equivalent to another machine. Composes (`PortEquiv.trans`).
* `Module.portsMatch`: the matching of two modules' ports by name and width.
* `EquivAfter`: equivalence after the same reset input prefix.
-/

namespace VB
namespace Mealy

variable {I I' O O' : Type}

/-- Precompose the inputs. -/
def pre (f : I' → I) (M : Mealy I O) : Mealy I' O :=
  ⟨M.S, M.init, fun s i => M.out s (f i), fun s i => M.next s (f i)⟩

/-- Postcompose the outputs. -/
def post (g : O → O') (M : Mealy I O) : Mealy I O' :=
  ⟨M.S, M.init, fun s i => g (M.out s i), M.next⟩

theorem Equiv.pre {M N : Mealy I O} (f : I' → I) (h : Equiv M N) : Equiv (M.pre f) (N.pre f) := by
  obtain ⟨R, hb, h1, h2⟩ := h
  exact ⟨R, fun s t hr i => hb s t hr (f i), h1, h2⟩

theorem Equiv.post {M N : Mealy I O} (g : O → O') (h : Equiv M N) : Equiv (M.post g) (N.post g) := by
  obtain ⟨R, hb, h1, h2⟩ := h
  refine ⟨R, fun s t hr i => ?_, h1, h2⟩
  obtain ⟨a, b⟩ := hb s t hr i
  exact ⟨congrArg g a, b⟩

theorem pre_id (M : Mealy I O) : M.pre id = M := rfl
theorem post_id (M : Mealy I O) : M.post id = M := rfl

end Mealy

open Mealy

/-- The first `n` entries of `a` read through the index map `π`. -/
def reindex (n : Nat) (π : Nat → Nat) (a : Array Val) : Array Val :=
  (Array.range n).map fun j => a.getD (π j) default

theorem reindex_size (n : Nat) (π : Nat → Nat) (a : Array Val) : (reindex n π a).size = n := by
  simp [reindex]

theorem reindex_getD (n : Nat) (π : Nat → Nat) (a : Array Val) (j : Nat) (hj : j < n) :
    (reindex n π a).getD j default = a.getD (π j) default := by
  simp [reindex, Array.getD_eq_getD_getElem?, hj]

theorem arr_ext_getD (a b : Array Val) (hs : a.size = b.size)
    (h : ∀ j, j < a.size → a.getD j default = b.getD j default) : a = b := by
  apply Array.ext hs
  intro i h1 h2
  have := h i h1
  simpa [Array.getD_eq_getD_getElem?, h1, h2] using this

theorem reindex_ext (n : Nat) (π π' : Nat → Nat) (a b : Array Val)
    (h : ∀ j, j < n → a.getD (π j) default = b.getD (π' j) default) :
    reindex n π a = reindex n π' b := by
  unfold reindex
  apply Array.ext (by simp)
  intro i h1 h2
  simp only [Array.getElem_map, Array.getElem_range]
  exact h i (by simpa using h1)

/-- `MA`, with inputs `j < nAi` read from position `πi j` of the incoming array and
    outputs `j < nBo` taken from position `πo j` of its output array, is `MB`. -/
def PortEquiv (MA MB : Machine) (nAi nBo : Nat) (πi πo : Nat → Nat) : Prop :=
  Equiv ((MA.pre (reindex nAi πi)).post (reindex nBo πo)) MB

theorem PortEquiv.congr_left {MA MA' MB : Machine} {nAi nBo : Nat} {πi πo : Nat → Nat}
    (h : Equiv MA MA') (h' : PortEquiv MA' MB nAi nBo πi πo) : PortEquiv MA MB nAi nBo πi πo :=
  Equiv.trans (Equiv.post _ (Equiv.pre _ h)) h'

theorem PortEquiv.congr_right {MA MB MB' : Machine} {nAi nBo : Nat} {πi πo : Nat → Nat}
    (h : PortEquiv MA MB nAi nBo πi πo) (h' : Equiv MB MB') : PortEquiv MA MB' nAi nBo πi πo :=
  Equiv.trans h h'

/-- Port matchings compose. `hi`: every input of `A` lands inside `B`'s inputs;
    `ho`: every output of `C` is taken from inside `B`'s outputs. -/
theorem PortEquiv.trans {MA MB MC : Machine} {nAi nBi nBo nCo : Nat}
    {πi πo πi' πo' : Nat → Nat}
    (hi : ∀ j, j < nAi → πi j < nBi) (ho : ∀ j, j < nCo → πo' j < nBo)
    (h1 : PortEquiv MA MB nAi nBo πi πo) (h2 : PortEquiv MB MC nBi nCo πi' πo') :
    PortEquiv MA MC nAi nCo (fun j => πi' (πi j)) (fun j => πo (πo' j)) := by
  have e1 := Equiv.post (reindex nCo πo') (Equiv.pre (reindex nBi πi') h1)
  refine Equiv.trans ?_ h2
  have hin : ∀ c, reindex nAi (fun j => πi' (πi j)) c = reindex nAi πi (reindex nBi πi' c) := by
    intro c
    apply arr_ext_getD _ _ (by simp [reindex_size])
    intro j hj
    rw [reindex_size] at hj
    rw [reindex_getD _ _ _ _ hj, reindex_getD _ _ _ _ hj, reindex_getD _ _ _ _ (hi j hj)]
  have hout : ∀ a, reindex nCo (fun j => πo (πo' j)) a = reindex nCo πo' (reindex nBo πo a) := by
    intro a
    apply arr_ext_getD _ _ (by simp [reindex_size])
    intro j hj
    rw [reindex_size] at hj
    rw [reindex_getD _ _ _ _ hj, reindex_getD _ _ _ _ hj, reindex_getD _ _ _ _ (ho j hj)]
  have : ((MA.pre (reindex nAi fun j => πi' (πi j))).post (reindex nCo fun j => πo (πo' j))) =
      ((((MA.pre (reindex nAi πi)).post (reindex nBo πo)).pre (reindex nBi πi')).post
        (reindex nCo πo')) := by
    unfold Mealy.pre Mealy.post
    simp only [hin, hout]
  rw [this]
  exact e1

/-! ### Matching ports by name and width -/

def portKey (m : Module) (x : VarId) : String × Nat :=
  ((m.vars.getD x default).name, (m.vars.getD x default).width)

/-- Index of the input of `B` with the given name and width. -/
def findIn (B : Module) (key : String × Nat) : Option Nat :=
  (List.range B.inputs.size).find? fun i => portKey B (B.inputs.getD i 0) == key

def findOut (A : Module) (key : String × Nat) : Option Nat :=
  (List.range A.outputs.size).find? fun i => portKey A (A.outputs.getD i 0) == key

/-- Where input `j` of `A` is found in `B`. -/
def Module.piOf (A B : Module) (j : Nat) : Nat := (findIn B (portKey A (A.inputs.getD j 0))).getD 0

/-- Where output `j` of `B` is found in `A`. -/
def Module.poOf (A B : Module) (j : Nat) : Nat := (findOut A (portKey B (B.outputs.getD j 0))).getD 0

/-- Every input of `A` has a same-named, same-width input of `B`, and every output of
    `B` one of `A` (extra outputs of `A`, extra inputs of `B` are dropped). -/
def Module.portsMatch (A B : Module) : Bool :=
  (List.range A.inputs.size).all (fun j => (findIn B (portKey A (A.inputs.getD j 0))).isSome) &&
  (List.range B.outputs.size).all (fun j => (findOut A (portKey B (B.outputs.getD j 0))).isSome)

theorem Module.portsMatch_sound (A B : Module) (h : A.portsMatch B = true) :
    (∀ j, j < A.inputs.size → A.piOf B j < B.inputs.size ∧
      portKey A (A.inputs.getD j 0) = portKey B (B.inputs.getD (A.piOf B j) 0)) ∧
    (∀ j, j < B.outputs.size → A.poOf B j < A.outputs.size ∧
      portKey B (B.outputs.getD j 0) = portKey A (A.outputs.getD (A.poOf B j) 0)) := by
  simp only [Module.portsMatch, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨h1, h2⟩ := h
  constructor
  · intro j hj
    have hs := h1 j hj
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hs
    have hf := List.find?_some hi
    have hm := List.mem_range.mp (List.mem_of_find?_eq_some hi)
    simp only [Module.piOf, hi, Option.getD_some]
    exact ⟨hm, (eq_of_beq hf).symm⟩
  · intro j hj
    have hs := h2 j hj
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hs
    have hf := List.find?_some hi
    have hm := List.mem_range.mp (List.mem_of_find?_eq_some hi)
    simp only [Module.poOf, hi, Option.getD_some]
    exact ⟨hm, (eq_of_beq hf).symm⟩

/-- Module `A`'s machine, through the name/width port matching with `B`, is `B`'s machine. -/
def Module.PortsEquiv (A B : Module) (MA MB : Machine) : Prop :=
  A.portsMatch B = true ∧
    PortEquiv MA MB A.inputs.size B.outputs.size (A.piOf B) (A.poOf B)

/-! ### V5: equivalence after a reset sequence -/

/-- Run the reset inputs `r` from any initial state of either machine; afterwards the
    machines are bisimilar (and every initial state of one reaches a related state of the other). -/
def EquivAfter {I O : Type} (r : List I) (M N : Mealy I O) : Prop :=
  ∃ R : M.S → N.S → Prop, Bisim M N R ∧
    (∀ s, M.init s → ∃ t, N.init t ∧ R (M.run s r) (N.run t r)) ∧
    (∀ t, N.init t → ∃ s, M.init s ∧ R (M.run s r) (N.run t r))

namespace Mealy
variable {I O : Type}

theorem Equiv.toAfter (r : List I) {M N : Mealy I O} (h : Equiv M N) : EquivAfter r M N := by
  obtain ⟨R, hb, h1, h2⟩ := h
  refine ⟨R, hb, fun s hs => ?_, fun t ht => ?_⟩
  · obtain ⟨t, ht, hr⟩ := h1 s hs
    exact ⟨t, ht, hb.run r s t hr⟩
  · obtain ⟨s, hs, hr⟩ := h2 t ht
    exact ⟨s, hs, hb.run r s t hr⟩

theorem EquivAfter.refl (r : List I) (M : Mealy I O) : EquivAfter r M M := (Equiv.refl M).toAfter r

theorem EquivAfter.symm {r : List I} {M N : Mealy I O} (h : EquivAfter r M N) : EquivAfter r N M := by
  obtain ⟨R, hb, h1, h2⟩ := h
  refine ⟨fun t s => R s t, fun t s hr i => ?_, fun t ht => ?_, fun s hs => ?_⟩
  · obtain ⟨a, b⟩ := hb s t hr i
    exact ⟨a.symm, b⟩
  · obtain ⟨s, hs, hr⟩ := h2 t ht; exact ⟨s, hs, hr⟩
  · obtain ⟨t, ht, hr⟩ := h1 s hs; exact ⟨t, ht, hr⟩

theorem EquivAfter.trans {r : List I} {M N P : Mealy I O} (h₁ : EquivAfter r M N)
    (h₂ : EquivAfter r N P) : EquivAfter r M P := by
  obtain ⟨R, hb, a1, a2⟩ := h₁
  obtain ⟨Q, hq, b1, b2⟩ := h₂
  refine ⟨fun s u => ∃ t, R s t ∧ Q t u, ?_, ?_, ?_⟩
  · rintro s u ⟨t, hr, hq'⟩ i
    exact ⟨(hb s t hr i).1.trans (hq t u hq' i).1, _, (hb s t hr i).2, (hq t u hq' i).2⟩
  · intro s hs
    obtain ⟨t, ht, hr⟩ := a1 s hs
    obtain ⟨u, hu, hq'⟩ := b1 t ht
    exact ⟨u, hu, _, hr, hq'⟩
  · intro u hu
    obtain ⟨t, ht, hq'⟩ := b2 u hu
    obtain ⟨s, hs, hr⟩ := a2 t ht
    exact ⟨s, hs, _, hr, hq'⟩

/-- Longer resets: the same machines stay equivalent after any extra inputs. -/
theorem EquivAfter.append {r : List I} {M N : Mealy I O} (h : EquivAfter r M N) (r' : List I) :
    EquivAfter (r ++ r') M N := by
  obtain ⟨R, hb, h1, h2⟩ := h
  refine ⟨R, hb, fun s hs => ?_, fun t ht => ?_⟩
  · obtain ⟨t, ht, hr⟩ := h1 s hs
    refine ⟨t, ht, ?_⟩
    rw [run_append, run_append]; exact hb.run r' _ _ hr
  · obtain ⟨s, hs, hr⟩ := h2 t ht
    refine ⟨s, hs, ?_⟩
    rw [run_append, run_append]; exact hb.run r' _ _ hr

/-- Equal outputs on every input sequence after the reset. -/
theorem EquivAfter.outs {r : List I} {M N : Mealy I O} (h : EquivAfter r M N) (s : M.S)
    (hs : M.init s) : ∃ t, N.init t ∧ ∀ is, M.outs (M.run s r) is = N.outs (N.run t r) is := by
  obtain ⟨R, hb, h1, -⟩ := h
  obtain ⟨t, ht, hr⟩ := h1 s hs
  exact ⟨t, ht, fun is => hb.outs is _ _ hr⟩

theorem EquivAfter.nil {M N : Mealy I O} : EquivAfter [] M N ↔ Equiv M N := by
  constructor
  · rintro ⟨R, hb, h1, h2⟩; exact ⟨R, hb, h1, h2⟩
  · exact fun h => h.toAfter []

end Mealy

end VB
