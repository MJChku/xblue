-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

/-
  XBlue.Basic — typed indices into signature lists, and heterogeneous lists
  of values indexed by those signatures. Registers, wires, inputs and netlist
  signals are indexed by bit width (`ι = Nat`); arrays by (address width,
  data width).
-/

namespace XBlue

variable {ι : Type}

/-- A typed index: `Mem ws w` points at an entry of width `w` in `ws`. -/
inductive Mem {ι : Type} : List ι → ι → Type where
  | here {w : ι} {ws : List ι} : Mem (w :: ws) w
  | there {v w : ι} {ws : List ι} : Mem ws w → Mem (v :: ws) w

namespace Mem

def idx {ws : List ι} {w : ι} : Mem ws w → Nat
  | .here => 0
  | .there m => m.idx + 1

/-- Embed an index of `R` into `R ++ S`. -/
def inl {S : List ι} : {R : List ι} → {w : ι} → Mem R w → Mem (R ++ S) w
  | _ :: _, _, .here => .here
  | _ :: _, _, .there m => .there (inl m)

/-- Embed an index of `S` into `R ++ S`. -/
def inr {S : List ι} : (R : List ι) → {w : ι} → Mem S w → Mem (R ++ S) w
  | [], _, m => m
  | _ :: R, _, m => .there (inr R m)

end Mem

/-- A list of `f w` for each width `w` in the index list. -/
inductive HList {ι : Type} (f : ι → Type) : List ι → Type where
  | nil : HList f []
  | cons {w : ι} {ws : List ι} : f w → HList f ws → HList f (w :: ws)

namespace HList

variable {f g h h' : ι → Type}

def get : {ws : List ι} → {w : ι} → HList f ws → Mem ws w → f w
  | _, _, .cons x _, .here => x
  | _, _, .cons _ xs, .there m => xs.get m

def set : {ws : List ι} → {w : ι} → HList f ws → Mem ws w → f w → HList f ws
  | _, _, .cons _ xs, .here, y => .cons y xs
  | _, _, .cons x xs, .there m, y => .cons x (xs.set m y)

def map (k : ∀ {w}, f w → g w) : {ws : List ι} → HList f ws → HList g ws
  | _, .nil => .nil
  | _, .cons x xs => .cons (k x) (xs.map k)

/-- Pointwise choice by position: entry `i` comes from `b` when `p i`. -/
def select (p : Nat → Bool) : {ws : List ι} → HList f ws → HList f ws → HList f ws
  | _, .nil, .nil => .nil
  | _, .cons x xs, .cons y ys => .cons (if p 0 then y else x) (select (fun i => p (i + 1)) xs ys)

def append : {R S : List ι} → HList f R → HList f S → HList f (R ++ S)
  | _, _, .nil, ys => ys
  | _, _, .cons x xs, ys => .cons x (xs.append ys)

def zip {f g : ι → Type} : {ws : List ι} → HList f ws → HList g ws →
    HList (fun w => f w × g w) ws
  | _, .nil, .nil => .nil
  | _, .cons x xs, .cons y ys => .cons (x, y) (zip xs ys)

def map2 (k : ∀ {w}, f w → g w → h w) : {ws : List ι} → HList f ws → HList g ws → HList h ws
  | _, .nil, .nil => .nil
  | _, .cons x xs, .cons y ys => .cons (k x y) (map2 k xs ys)

/-- Every index of `ws`, in order. -/
def mems : (ws : List ι) → HList (Mem ws) ws
  | [] => .nil
  | _ :: ws => .cons .here ((mems ws).map .there)

@[simp] theorem get_set_same {ws : List ι} {w : ι} (xs : HList f ws) (m : Mem ws w) (y : f w) :
    (xs.set m y).get m = y := by
  induction m with
  | here => cases xs; rfl
  | there m ih => cases xs; exact ih _ _

@[simp] theorem get_map (k : ∀ {w}, f w → g w) {ws : List ι} {w : ι}
    (xs : HList f ws) (m : Mem ws w) : (xs.map k).get m = k (xs.get m) := by
  induction m with
  | here => cases xs; rfl
  | there m ih => cases xs; exact ih _

/-- Writing one position leaves every other position unchanged, whatever its
    width. -/
theorem get_set_ne {ws : List ι} {w w' : ι} (xs : HList f ws) (m : Mem ws w) (m' : Mem ws w')
    (y : f w) (h : m.idx ≠ m'.idx) : (xs.set m y).get m' = xs.get m' := by
  induction m generalizing w' with
  | here => cases m' with
    | here => exact absurd rfl h
    | there m' => cases xs; rfl
  | there m ih => cases m' with
    | here => cases xs; rfl
    | there m' =>
      cases xs
      exact ih _ _ _ (fun e => h (by simp [Mem.idx, e]))

theorem map_set (k : ∀ {w}, f w → g w) {ws : List ι} {w : ι}
    (xs : HList f ws) (m : Mem ws w) (y : f w) :
    (xs.set m y).map k = (xs.map k).set m (k y) := by
  induction m with
  | here => cases xs; rfl
  | there m ih => cases xs; simp only [set, map, ih]

theorem map_map (k : ∀ {w}, f w → g w) (k' : ∀ {w}, g w → h w) {ws : List ι}
    (xs : HList f ws) : (xs.map k).map k' = xs.map (fun x => k' (k x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [map, ih]

theorem map_congr {k k' : ∀ {w}, f w → g w} (hk : ∀ w (x : f w), k x = k' x)
    {ws : List ι} (xs : HList f ws) : xs.map k = xs.map k' := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [map, ih, hk]

theorem map_id' {ws : List ι} (xs : HList f ws) : xs.map (fun x => x) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [map, ih]

theorem map_select (k : ∀ {w}, f w → g w) (p : Nat → Bool) {ws : List ι}
    (a b : HList f ws) : (select p a b).map k = select p (a.map k) (b.map k) := by
  induction a generalizing p with
  | nil => cases b; rfl
  | cons x xs ih =>
    cases b
    simp only [select, map, ih]
    split <;> rfl

theorem get_select (p : Nat → Bool) {ws : List ι} {w : ι}
    (a b : HList f ws) (m : Mem ws w) :
    (select p a b).get m = if p m.idx then b.get m else a.get m := by
  induction m generalizing p with
  | here => cases a; cases b; rfl
  | there m ih => cases a; cases b; exact ih _ _ _

@[simp] theorem get_append_inl {R S : List ι} {w : ι} (xs : HList f R) (ys : HList f S)
    (m : Mem R w) : (xs.append ys).get (Mem.inl m) = xs.get m := by
  induction m with
  | here => cases xs; rfl
  | there m ih => cases xs; exact ih _

@[simp] theorem get_append_inr {R S : List ι} {w : ι} (xs : HList f R) (ys : HList f S)
    (m : Mem S w) : (xs.append ys).get (Mem.inr R m) = ys.get m := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

theorem mems_map_get {ws : List ι} (xs : HList f ws) :
    (mems ws).map (fun m => xs.get m) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [mems, map, map_map]
    exact congrArg _ ih

theorem set_get_self {ws : List ι} {w : ι} (xs : HList f ws) (m : Mem ws w) :
    xs.set m (xs.get m) = xs := by
  induction m with
  | here => cases xs; rfl
  | there m ih => cases xs; simp only [set, get, ih]

@[simp] theorem get_map2 (k : ∀ {w}, f w → g w → h w) {ws : List ι} {w : ι}
    (xs : HList f ws) (ys : HList g ws) (m : Mem ws w) :
    (map2 k xs ys).get m = k (xs.get m) (ys.get m) := by
  induction m with
  | here => cases xs; cases ys; rfl
  | there m ih => cases xs; cases ys; exact ih _ _

theorem map2_set (k : ∀ {w}, f w → g w → h w) {ws : List ι} {w : ι}
    (xs : HList f ws) (ys : HList g ws) (m : Mem ws w) (x : f w) :
    map2 k (xs.set m x) ys = (map2 k xs ys).set m (k x (ys.get m)) := by
  induction m with
  | here => cases xs; cases ys; rfl
  | there m ih => cases xs; cases ys; simp only [set, map2, get, ih]

theorem map2_select (k : ∀ {w}, f w → g w → h w) (p : Nat → Bool) {ws : List ι}
    (a b : HList f ws) (ys : HList g ws) :
    map2 k (select p a b) ys = select p (map2 k a ys) (map2 k b ys) := by
  induction a generalizing p with
  | nil => cases b; cases ys; rfl
  | cons x xs ih =>
    cases b; cases ys
    simp only [select, map2, ih]
    split <;> rfl

theorem map2_congr {k k' : ∀ {w}, f w → g w → h w} (hk : ∀ w (x : f w) (y : g w), k x y = k' x y)
    {ws : List ι} (xs : HList f ws) (ys : HList g ws) : map2 k xs ys = map2 k' xs ys := by
  induction xs with
  | nil => cases ys; rfl
  | cons x xs ih => cases ys; simp only [map2, ih, hk]

theorem map2_map (j : ∀ {w}, h w → f w) (k : ∀ {w}, f w → g w → h w) {ws : List ι}
    (xs : HList h ws) (ys : HList g ws) :
    map2 k (xs.map j) ys = map2 (fun x y => k (j x) y) xs ys := by
  induction xs with
  | nil => cases ys; rfl
  | cons x xs ih => cases ys; simp only [map, map2, ih]

theorem map2_map_eq (j : ∀ {w}, h w → f w) {k : ∀ {w}, f w → g w → h' w}
    {k' : ∀ {w}, h w → g w → h' w} (hk : ∀ w (x : h w) (y : g w), k (j x) y = k' x y)
    {ws : List ι} (xs : HList h ws) (ys : HList g ws) : map2 k (xs.map j) ys = map2 k' xs ys := by
  induction xs with
  | nil => cases ys; rfl
  | cons x xs ih => cases ys; simp only [map, map2, ih, hk]

theorem map2_snd {ws : List ι} (xs : HList f ws) (ys : HList g ws) :
    map2 (fun _ y => y) xs ys = ys := by
  induction xs with
  | nil => cases ys; rfl
  | cons x xs ih => cases ys; simp only [map2, ih]

end HList

/-- A vector of bit-vector values, one per width. -/
abbrev Env := HList (ι := Nat) BitVec

end XBlue
