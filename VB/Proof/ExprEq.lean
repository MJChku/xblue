-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import VB.Syntax

/-!
# Structural equality of `VB` expressions

`eqA a b` decides that two expressions (of possibly different widths) are the same
term; `eqA_sound` turns `true` into equality (`HEq`). Used by the emitter's sharing
check (`XBlue.EmitCheck`) and by common-subexpression elimination (`VB.Opt`).
-/

namespace VB

/-- Structural equality of expressions of possibly different widths. -/
def eqA : {w : Nat} → VB.Expr w → {v : Nat} → VB.Expr v → Bool
  | w, .const x, v, b => match b with
    | .const y => if h : w = v then decide (x = h ▸ y) else false
    | _ => false
  | w, .var x _, v, b => match b with
    | .var y _ => x == y && w == v
    | _ => false
  | w, .mem m _ a, v, b => match b with
    | .mem m' _ a' => m == m' && w == v && eqA a a'
    | _ => false
  | _, .un op a, _, b => match b with
    | .un op' a' => decide (op = op') && eqA a a'
    | _ => false
  | _, .bin op a b, _, c => match c with
    | .bin op' a' b' => decide (op = op') && eqA a a' && eqA b b'
    | _ => false
  | _, .cmp op a b, _, c => match c with
    | .cmp op' a' b' => decide (op = op') && eqA a a' && eqA b b'
    | _ => false
  | _, .red op a, _, b => match b with
    | .red op' a' => decide (op = op') && eqA a a'
    | _ => false
  | _, .shift op a b, _, c => match c with
    | .shift op' a' b' => decide (op = op') && eqA a a' && eqA b b'
    | _ => false
  | _, .mux c t e, _, b => match b with
    | .mux c' t' e' => eqA c c' && eqA t t' && eqA e e'
    | _ => false
  | _, .concat a b, _, c => match c with
    | .concat a' b' => eqA a a' && eqA b b'
    | _ => false
  | _, .repl n a, _, b => match b with
    | .repl n' a' => n == n' && eqA a a'
    | _ => false
  | _, .zext n a, _, b => match b with
    | .zext n' a' => n == n' && eqA a a'
    | _ => false
  | _, .sext n a, _, b => match b with
    | .sext n' a' => n == n' && eqA a a'
    | _ => false
  | _, .extract lo n a, _, b => match b with
    | .extract lo' n' a' => lo == lo' && n == n' && eqA a a'
    | _ => false
  | _, .dynExtract n a b, _, c => match c with
    | .dynExtract n' a' b' => n == n' && eqA a a' && eqA b b'
    | _ => false

theorem eqA_sound : ∀ {w : Nat} (a : VB.Expr w) {v : Nat} (b : VB.Expr v),
    eqA a b = true → w = v ∧ HEq a b := by
  intro w a
  induction a with
  | const x =>
    intro v b h
    cases b <;> simp only [eqA, Bool.false_eq_true] at h
    rename_i y
    split at h
    · rename_i hw; subst hw; simp at h; subst h; exact ⟨rfl, HEq.rfl⟩
    · simp at h
  | var x w =>
    intro v b h
    cases b <;> simp only [eqA, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1 h2; exact ⟨rfl, HEq.rfl⟩
  | mem m w a ih =>
    intro v b h
    cases b <;> simp only [eqA, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨e1, e2⟩ := ih _ h3
    subst h1 h2 e1; exact ⟨rfl, heq_of_eq (by cases eq_of_heq e2; rfl)⟩
  | un op a ih =>
    intro v b h
    cases b <;> simp only [eqA, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨e1, e2⟩ := ih _ h2
    subst h1 e1; exact ⟨rfl, heq_of_eq (by cases eq_of_heq e2; rfl)⟩
  | bin op a b iha ihb =>
    intro v c h
    cases c <;> simp only [eqA, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨e1, e2⟩ := iha _ h2
    obtain ⟨e3, e4⟩ := ihb _ h3
    subst h1 e1; exact ⟨rfl, heq_of_eq (by cases eq_of_heq e2; cases eq_of_heq e4; rfl)⟩
  | cmp op a b iha ihb =>
    intro v c h
    cases c <;> simp only [eqA, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨e1, e2⟩ := iha _ h2
    obtain ⟨e3, e4⟩ := ihb _ h3
    subst h1 e1; exact ⟨rfl, heq_of_eq (by cases eq_of_heq e2; cases eq_of_heq e4; rfl)⟩
  | red op a ih =>
    intro v b h
    cases b <;> simp only [eqA, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨e1, e2⟩ := ih _ h2
    subst h1 e1; exact ⟨rfl, heq_of_eq (by cases eq_of_heq e2; rfl)⟩
  | shift op a b iha ihb =>
    intro v c h
    cases c <;> simp only [eqA, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨e1, e2⟩ := iha _ h2
    obtain ⟨e3, e4⟩ := ihb _ h3
    subst h1 e1 e3; exact ⟨rfl, heq_of_eq (by cases eq_of_heq e2; cases eq_of_heq e4; rfl)⟩
  | mux c t e ihc iht ihe =>
    intro v b h
    cases b <;> simp only [eqA, Bool.false_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨e1, e2⟩ := ihc _ h1
    obtain ⟨e3, e4⟩ := iht _ h2
    obtain ⟨e5, e6⟩ := ihe _ h3
    subst e3; exact ⟨rfl, heq_of_eq (by cases eq_of_heq e2; cases eq_of_heq e4; cases eq_of_heq e6; rfl)⟩
  | concat a b iha ihb =>
    intro v c h
    cases c <;> simp only [eqA, Bool.false_eq_true, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨e1, e2⟩ := iha _ h1
    obtain ⟨e3, e4⟩ := ihb _ h2
    subst e1 e3; exact ⟨rfl, heq_of_eq (by cases eq_of_heq e2; cases eq_of_heq e4; rfl)⟩
  | repl n a ih =>
    intro v b h
    cases b <;> simp only [eqA, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨e1, e2⟩ := ih _ h2
    subst h1 e1; exact ⟨rfl, heq_of_eq (by cases eq_of_heq e2; rfl)⟩
  | zext n a ih =>
    intro v b h
    cases b <;> simp only [eqA, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨e1, e2⟩ := ih _ h2
    subst h1 e1; exact ⟨rfl, heq_of_eq (by cases eq_of_heq e2; rfl)⟩
  | sext n a ih =>
    intro v b h
    cases b <;> simp only [eqA, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨e1, e2⟩ := ih _ h2
    subst h1 e1; exact ⟨rfl, heq_of_eq (by cases eq_of_heq e2; rfl)⟩
  | extract lo n a ih =>
    intro v b h
    cases b <;> simp only [eqA, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h0, h1⟩, h2⟩ := h
    obtain ⟨e1, e2⟩ := ih _ h2
    subst h0 h1 e1; exact ⟨rfl, heq_of_eq (by cases eq_of_heq e2; rfl)⟩
  | dynExtract n a b iha ihb =>
    intro v c h
    cases c <;> simp only [eqA, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨e1, e2⟩ := iha _ h2
    obtain ⟨e3, e4⟩ := ihb _ h3
    subst h1 e1 e3; exact ⟨rfl, heq_of_eq (by cases eq_of_heq e2; cases eq_of_heq e4; rfl)⟩

end VB
