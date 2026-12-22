-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import Std.Data.String.ToNat
import Init.Data.String.Lemmas.Pattern.TakeDrop.String

namespace XBlue.Names

/-- Compiler-generated intermediate signal. -/
def tempName (n : Nat) : String := "_t" ++ toString n

/-- Compiler-generated wire-default signal. -/
def initName (name : String) : String := name ++ "_init"

/-- Exactly the reserved-name exclusions of the rule lowering interface. -/
structure Allowed (name : String) : Prop where
  noTemp : name.startsWith "_t" = false
  noInit : name.endsWith "_init" = false
  notClk : name ≠ "clk"
  notRst : name ≠ "rst"

theorem tempName_injective : Function.Injective tempName := by
  intro a b h
  apply Nat.repr_injective
  simpa only [tempName, String.append_right_inj, Nat.toString_eq_repr] using h

theorem initName_injective : Function.Injective initName := by
  intro a b h
  exact (String.append_left_inj "_init").mp h

@[simp] theorem tempName_eq_iff {a b : Nat} : tempName a = tempName b ↔ a = b :=
  ⟨fun h => tempName_injective h, fun h => congrArg tempName h⟩

@[simp] theorem initName_eq_iff {a b : String} : initName a = initName b ↔ a = b :=
  ⟨fun h => initName_injective h, fun h => congrArg initName h⟩

theorem tempName_startsWith (n : Nat) : (tempName n).startsWith "_t" = true := by
  simp [tempName, String.startsWith_string_iff, String.toList_append]

theorem initName_endsWith (name : String) : (initName name).endsWith "_init" = true := by
  rw [← String.endsWith_toSlice, String.Slice.endsWith_string_iff]
  simp [initName, String.toList_append]

theorem tempName_ne_user (n : Nat) {name : String}
    (h : name.startsWith "_t" = false) : tempName n ≠ name := by
  intro same
  have starts := tempName_startsWith n
  rw [same, h] at starts
  contradiction

theorem initName_ne_user (name : String) {other : String}
    (h : other.endsWith "_init" = false) : initName name ≠ other := by
  intro same
  have ends := initName_endsWith name
  rw [same, h] at ends
  contradiction

/-- Appending `_init` cannot create the reserved `_t` prefix. -/
theorem initName_noTemp {name : String} (h : name.startsWith "_t" = false) :
    (initName name).startsWith "_t" = false := by
  rw [String.startsWith_string_eq_false_iff] at h ⊢
  simp only [initName, String.toList_append]
  generalize he : name.toList = cs at h ⊢
  cases cs with
  | nil => simp
  | cons c cs =>
    cases cs with
    | nil => simp
    | cons d cs => simpa using h

theorem tempName_ne_initName (n : Nat) {name : String}
    (h : name.startsWith "_t" = false) : tempName n ≠ initName name :=
  tempName_ne_user n (initName_noTemp h)


@[simp] theorem tempName_ne_clk (n : Nat) : tempName n ≠ "clk" :=
  tempName_ne_user n (by simp [String.startsWith_string_eq_false_iff])

@[simp] theorem tempName_ne_rst (n : Nat) : tempName n ≠ "rst" :=
  tempName_ne_user n (by simp [String.startsWith_string_eq_false_iff])

@[simp] theorem initName_ne_clk (name : String) : initName name ≠ "clk" :=
  initName_ne_user name (by decide)

@[simp] theorem initName_ne_rst (name : String) : initName name ≠ "rst" :=
  initName_ne_user name (by decide)

end XBlue.Names
