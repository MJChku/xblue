import XBlue.Core.Basic
import XBlue.Core.Memory

namespace XBlue

/-- Physical memory geometry. `depth` counts words independently of the address
width; `granule` counts bits per write-mask lane. Legacy pairs select full depth
and byte masks. Checked SV emission requires positive geometry and addressable depth. -/
structure ArrayShape where
  fst : Nat
  snd : Nat
  depth : Nat := 2^fst
  granule : Nat := 8
  deriving DecidableEq

@[reducible] instance : Coe (Nat × Nat) ArrayShape :=
  ⟨fun p => ⟨p.1, p.2, 2^p.1, 8⟩⟩

abbrev arrayWidth (s : ArrayShape) : Nat := Memory.packedWidth s.1 s.2 s.depth
abbrev ArrayValue (s : ArrayShape) := BitVec (arrayWidth s)
abbrev Arrays (ss : List ArrayShape) := HList ArrayValue ss

namespace Mem

def mapIndex {α β : Type} (f : α → β) {xs : List α} {x : α} :
    Mem xs x → Mem (xs.map f) (f x)
  | .here => .here
  | .there m => .there (mapIndex f m)

/-- Eliminate a membership in mapped widths without assuming width injectivity. -/
theorem mapIndex_cases {α β : Type} (f : α → β) {xs : List α}
    (P : ∀ y, Mem (xs.map f) y → Prop)
    (h : ∀ x (m : Mem xs x), P (f x) (m.mapIndex f)) :
    ∀ y (m : Mem (xs.map f) y), P y m := by
  induction xs with
  | nil => intro y m; cases m
  | cons x xs ih =>
    intro y m
    cases m with
    | here => exact h x .here
    | there m =>
      exact ih (fun y m => P y (.there m)) (fun y m => h y (.there m)) y m

end Mem

namespace HList

def reindex {α β : Type} {f : β → Type} (g : α → β) :
    {xs : List α} → HList (fun a => f (g a)) xs → HList f (xs.map g)
  | [], .nil => .nil
  | _ :: _, .cons x xs => .cons x (reindex g xs)

@[simp] theorem get_reindex {α β : Type} {f : β → Type} (g : α → β)
    {xs : List α} (h : HList (fun a => f (g a)) xs) {x : α} (m : Mem xs x) :
    (h.reindex g).get (m.mapIndex g) = h.get m := by
  induction m with
  | here => cases h; rfl
  | there m ih => cases h with | cons _ t => exact ih t

def fill {α : Type} {f : α → Type} (v : ∀ a, f a) : (xs : List α) → HList f xs
  | [] => .nil
  | x :: xs => .cons (v x) (fill v xs)

end HList

def Arrays.zero (ss : List ArrayShape) : Arrays ss := HList.fill (fun _ => 0) ss

def arrayNamesDefault (ss : List ArrayShape) : HList (fun _ => String) ss :=
  (HList.mems ss).map (fun m => "mem" ++ toString m.idx)

end XBlue
