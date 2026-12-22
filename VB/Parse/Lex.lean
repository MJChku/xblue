-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

/-!
# Lexer and preprocessor for firtool's Verilog subset (issue #37)

Splits a SystemVerilog source file, as emitted by CIRCT `firtool`, into
tokens, each tagged with its line. Comments are dropped. The only
preprocessor directives handled are ``ifdef NAME`` / ``ifndef NAME`` /
``else`` / ``endif``: the active branch is chosen against a fixed set of
defined macro names (`defines`), the inactive one is skipped without being
lexed. firtool puts register randomization (`initial` blocks) and
`USE_PROPERTY_AS_CONSTRAINT` assumptions in such blocks; none of their macros
is defined, so they disappear here. Any other directive in an active region
is an error.

This file has no dependencies. (Copied from the xblue-written `VBlue/Parse/Lex.lean`,
issue #37, into the clean-room `VB` namespace.)
-/

namespace VB.Parse

/-- A source error at a line. -/
structure Err where
  line : Nat
  msg : String
  deriving Repr

/-- A token. Numbers keep their raw text; `Parse.lean` interprets them. -/
inductive Tok where
  | ident (s : String)
  /-- `$name` (system function/task) -/
  | sys (s : String)
  /-- a numeric literal, e.g. `32'h1F`, `'h3`, `2'bx`, `8'sd5`, `12` -/
  | num (s : String)
  | str (s : String)
  /-- an operator or punctuation symbol -/
  | sym (s : String)
  | eof
  deriving Repr, BEq, Inhabited

def Tok.show : Tok → String
  | .ident s => s!"identifier '{s}'"
  | .sys s => s!"'{s}'"
  | .num s => s!"number '{s}'"
  | .str _ => "string literal"
  | .sym s => s!"'{s}'"
  | .eof => "end of file"

structure Token where
  tok : Tok
  line : Nat
  deriving Repr, Inhabited

private def isIdStart (c : UInt8) : Bool :=
  (c ≥ 'a'.toNat.toUInt8 && c ≤ 'z'.toNat.toUInt8) || (c ≥ 'A'.toNat.toUInt8 && c ≤ 'Z'.toNat.toUInt8) ||
    c == '_'.toNat.toUInt8
private def isDigit (c : UInt8) : Bool := c ≥ '0'.toNat.toUInt8 && c ≤ '9'.toNat.toUInt8
private def isIdChar (c : UInt8) : Bool := isIdStart c || isDigit c || c == '$'.toNat.toUInt8
private def isSpace (c : UInt8) : Bool :=
  c == 32 || c == 9 || c == 10 || c == 13 || c == 12

private def ch (c : Char) : UInt8 := c.toNat.toUInt8

/-- Operators, longest first. -/
private def symbols : List String :=
  ["<<<", ">>>", "===", "!==",
   "<<", ">>", "<=", ">=", "==", "!=", "&&", "||", "~&", "~|", "~^", "^~", "+:", "-:", "'{", "'(",
   "+", "-", "*", "/", "%", "&", "|", "^", "~", "!", "<", ">", "=", "?", ":", ";", ",", ".",
   "(", ")", "[", "]", "{", "}", "@", "#"]

private def slice (b : ByteArray) (i j : Nat) : String :=
  String.fromUTF8! (b.extract i j)

private def startsWithAt (b : ByteArray) (i : Nat) (s : String) : Bool :=
  let u := s.toUTF8
  i + u.size ≤ b.size && (List.range u.size).all fun k => b.get! (i + k) == u.get! k

/-- One frame of the ``ifdef`` stack: is the enclosing region active, is this
    branch active, has the `else` been seen. -/
private structure Cond where
  outer : Bool
  active : Bool
  seenElse : Bool

/-- Lex a whole file. `defines` are the macro names considered defined. -/
partial def lex (src : String) (defines : List String := []) : Except Err (Array Token) := do
  let b := src.toUTF8
  let n := b.size
  let mut i := 0
  let mut line := 1
  let mut stack : List Cond := []
  let mut acc : Array Token := #[]
  while true do
    let active := stack.all (·.active)
    if i ≥ n then
      if !stack.isEmpty then throw ⟨line, "unterminated `ifdef"⟩
      return acc.push ⟨.eof, line⟩
    let c := b.get! i
    if c == 10 then do i := (i + 1); line := (line + 1); continue
    if isSpace c then do i := (i + 1); continue
    -- comments
    if c == ch '/' && i + 1 < n && b.get! (i + 1) == ch '/' then
      let mut j := i
      while j < n && b.get! j != 10 do j := j + 1
      do i := j; continue
    if c == ch '/' && i + 1 < n && b.get! (i + 1) == ch '*' then
      let mut j := i + 2
      let mut l := line
      while j + 1 < n && !(b.get! j == ch '*' && b.get! (j + 1) == ch '/') do
        if b.get! j == 10 then l := l + 1
        j := j + 1
      if j + 1 ≥ n then throw ⟨line, "unterminated block comment"⟩
      do i := (j + 2); line := l; continue
    -- directives
    if c == ch '`' then
      let mut j := i + 1
      while j < n && isIdChar (b.get! j) do j := j + 1
      let d := slice b (i + 1) j
      let readName (k : Nat) : Nat × String := Id.run do
        let mut k := k
        while k < n && (b.get! k == 32 || b.get! k == 9) do k := k + 1
        let s := k
        while k < n && isIdChar (b.get! k) do k := k + 1
        return (k, slice b s k)
      match d with
      | "ifdef" | "ifndef" =>
          let (k, name) := readName j
          if name.isEmpty then throw ⟨line, s!"`{d} without a macro name"⟩
          let defined := defines.contains name
          let take := if d == "ifdef" then defined else !defined
          do i := k; stack := ({ outer := active, active := take, seenElse := false } :: stack); continue
      | "else" =>
          match stack with
          | top :: rest =>
              if top.seenElse then throw ⟨line, "second `else"⟩
              do i := j; stack := ({ top with active := !top.active, seenElse := true } :: rest); continue
          | [] => throw ⟨line, "`else without `ifdef"⟩
      | "endif" =>
          match stack with
          | _ :: rest => do i := j; stack := rest; continue
          | [] => throw ⟨line, "`endif without `ifdef"⟩
      | _ =>
          if active then throw ⟨line, s!"unsupported directive `{d}"⟩
          do i := j; continue
    -- inactive region: skip a character (strings may contain quotes; firtool
    -- never puts directives inside them)
    if !active then
      if c == ch '"' then
        let mut j := i + 1
        while j < n && b.get! j != ch '"' && b.get! j != 10 do
          if b.get! j == ch '\\' then j := j + 1
          j := j + 1
        do i := (j + 1); continue
      do i := (i + 1); continue
    -- strings
    if c == ch '"' then
      let mut j := i + 1
      while j < n && b.get! j != ch '"' do
        if b.get! j == 10 then throw ⟨line, "newline in string literal"⟩
        if b.get! j == ch '\\' then j := j + 1
        j := j + 1
      do acc := (acc.push ⟨.str (slice b (i + 1) (min j n)), line⟩); i := (j + 1); continue
    -- escaped identifiers
    if c == ch '\\' then
      let mut j := i + 1
      while j < n && !isSpace (b.get! j) do j := j + 1
      do acc := (acc.push ⟨.ident (slice b (i + 1) j), line⟩); i := j; continue
    if c == ch '$' then
      let mut j := i + 1
      while j < n && isIdChar (b.get! j) do j := j + 1
      do acc := (acc.push ⟨.sys (slice b i j), line⟩); i := j; continue
    if isIdStart c then
      let mut j := i + 1
      while j < n && isIdChar (b.get! j) do j := j + 1
      do acc := (acc.push ⟨.ident (slice b i j), line⟩); i := j; continue
    -- numbers: [size] ' [s] base digits | decimal
    let isBaseChar (x : UInt8) : Bool :=
      x == ch 'h' || x == ch 'H' || x == ch 'b' || x == ch 'B' || x == ch 'd' || x == ch 'D' ||
        x == ch 'o' || x == ch 'O'
    let isNumDigit (x : UInt8) : Bool :=
      isDigit x || (x ≥ ch 'a' && x ≤ ch 'f') || (x ≥ ch 'A' && x ≤ ch 'F') ||
        x == ch 'x' || x == ch 'X' || x == ch 'z' || x == ch 'Z' || x == ch '_' || x == ch '?'
    let based (k : Nat) : Option Nat := Id.run do
      -- at k: `'`; returns end of a based literal
      if !(k < n && b.get! k == ch '\'') then return none
      let mut k := k + 1
      if k < n && (b.get! k == ch 's' || b.get! k == ch 'S') then k := k + 1
      if !(k < n && isBaseChar (b.get! k)) then return none
      k := k + 1
      while k < n && (b.get! k == 32) do k := k + 1
      let s := k
      while k < n && isNumDigit (b.get! k) do k := k + 1
      if k == s then return none
      return some k
    if isDigit c then
      let mut j := i
      while j < n && (isDigit (b.get! j) || b.get! j == ch '_') do j := j + 1
      let mut k := j
      while k < n && b.get! k == 32 do k := k + 1
      match based k with
      | some e => do acc := (acc.push ⟨.num (slice b i e), line⟩); i := e; continue
      | none => do acc := (acc.push ⟨.num (slice b i j), line⟩); i := j; continue
    if c == ch '\'' then
      match based i with
      | some e => do acc := (acc.push ⟨.num (slice b i e), line⟩); i := e; continue
      | none =>
        if i + 1 < n && (b.get! (i + 1) == ch '0' || b.get! (i + 1) == ch '1') then
          do acc := (acc.push ⟨.num (slice b i (i + 2)), line⟩); i := (i + 2); continue
    match symbols.find? (startsWithAt b i) with
    | some s => do acc := acc.push ⟨.sym s, line⟩; i := i + s.toUTF8.size; continue
    | none => throw ⟨line, s!"unexpected character '{Char.ofNat c.toNat}'"⟩
  return acc

end VB.Parse
