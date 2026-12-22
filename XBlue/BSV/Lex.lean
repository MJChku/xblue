-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

/-
  XBlue.BSVLex — Bluespec sized literals such as `6'd0`, `27'h7ff`, `3'b101`.

  Lean's lexer reads `'d0` as a character literal before it looks at any
  token table, so the literal is read here character by character. The
  parser has no first token, so a syntax category tries it alongside `num`
  and keeps the longer match. A digit may be `?` (a bit-pattern literal such
  as `7'b01??011`, whose `?` bits match anything); the front end accepts
  those only where a pattern is matched (`matches`, `inside`).
-/
import Lean

namespace XBlue.BSV

open Lean Parser

def sizedLitKind : SyntaxNodeKind := `XBlue.BSV.sizedLit

def sizedLitFn : ParserFn := fun c s =>
  let start := s.pos
  let s := takeWhile1Fn Char.isDigit "sized literal" c s
  if s.hasError then s else
  let s := satisfyFn (· == '\'') "'" c s
  if s.hasError then s else
  let s := satisfyFn (fun ch => ch == 'd' || ch == 'h' || ch == 'b' || ch == 'o')
    "base d, h, b or o" c s
  if s.hasError then s else
  let s := takeWhile1Fn (fun ch => ch.isAlphanum || ch == '_' || ch == '?') "digits" c s
  mkNodeToken sizedLitKind start true c s

def sizedLit : Parser := { fn := sizedLitFn, info := {} }

open PrettyPrinter in
@[combinator_formatter sizedLit] def sizedLit.formatter : Formatter :=
  Formatter.visitAtom sizedLitKind
open PrettyPrinter in
@[combinator_parenthesizer sizedLit] def sizedLit.parenthesizer : Parenthesizer :=
  Parenthesizer.visitToken
attribute [run_parser_attribute_hooks] sizedLit

def tildeKind : SyntaxNodeKind := `XBlue.BSV.tilde

/-- Bitwise not, read as the single character `~`: an imported library
    declares the token `~r`, which would otherwise swallow `~resolve`. -/
def tildeFn : ParserFn := fun c s =>
  let start := s.pos
  let s := satisfyFn (· == '~') "~" c s
  mkNodeToken tildeKind start true c s

def tilde : Parser := { fn := tildeFn, info := {} }

open PrettyPrinter in
@[combinator_formatter tilde] def tilde.formatter : Formatter := Formatter.visitAtom tildeKind
open PrettyPrinter in
@[combinator_parenthesizer tilde] def tilde.parenthesizer : Parenthesizer :=
  Parenthesizer.visitToken
attribute [run_parser_attribute_hooks] tilde

/-- Width and value of `w'bdigits`. -/
def sizedLitValue (text : String) : Option (Nat × Nat) := do
  let [w, rest] := text.splitOn "'" | none
  let width ← w.toNat?
  let base ← match rest.front with
    | 'd' => some 10 | 'h' => some 16 | 'b' => some 2 | 'o' => some 8 | _ => none
  let digits := (rest.drop 1).toString.toList.filter (· != '_')
  if digits.isEmpty then none
  let value ← digits.foldlM (fun acc ch => do
    let d ← if ch.isDigit then some (ch.toNat - '0'.toNat)
      else if 'a' ≤ ch.toLower && ch.toLower ≤ 'f' then some (ch.toLower.toNat - 'a'.toNat + 10)
      else none
    if d < base then some (acc * base + d) else none) 0
  return (width, value)

/-- Width, care mask and value of a bit-pattern literal `w'b01??`, `w'h?f`,
    `w'o7?`: each `?` digit matches any bits (one bit in binary, three in
    octal, four in hex). The mask has a 1 for every bit that must match. -/
def sizedPatValue (text : String) : Option (Nat × Nat × Nat) := do
  let [w, rest] := text.splitOn "'" | none
  let width ← w.toNat?
  let k ← match rest.front with
    | 'b' => some 1 | 'o' => some 3 | 'h' => some 4 | _ => none
  let digits := (rest.drop 1).toString.toList.filter (· != '_')
  if digits.isEmpty then none
  let (care, value) ← digits.foldlM (fun (care, value) ch => do
    if ch == '?' then return (care <<< k, value <<< k)
    let d ← if ch.isDigit then some (ch.toNat - '0'.toNat)
      else if 'a' ≤ ch.toLower && ch.toLower ≤ 'f' then some (ch.toLower.toNat - 'a'.toNat + 10)
      else none
    if d < 2 ^ k then some ((care <<< k) ||| (2 ^ k - 1), (value <<< k) ||| d) else none) (0, 0)
  return (width, care % 2 ^ width, value)

end XBlue.BSV
