-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import VB.Parse.Lex
import VB.Parse.Syntax

/-!
# Parser for firtool's Verilog subset (issue #37)

Recursive descent over the tokens of `VB.Parse.lex`, producing the syntax
tree of `VB.Parse.Syntax`. Anything outside the subset is rejected with
the line of the offending token (`Err`). Expressions use the IEEE 1800-2017
operator precedence (Table 11-2); binary operators associate to the left,
`?:` to the right.
-/

namespace VB.Parse

structure PState where
  toks : Array Token
  pos : Nat

abbrev P := StateT PState (Except Err)

private def peekTok : P Token := do
  let s ← get
  return s.toks[s.pos]?.getD ⟨.eof, (s.toks.back?.map (·.line)).getD 0⟩

private def peekAt (k : Nat) : P Tok := do
  let s ← get
  return (s.toks[s.pos + k]?.map (·.tok)).getD .eof

private def peek : P Tok := return (← peekTok).tok
private def line : P Nat := return (← peekTok).line
private def advance : P Unit := modify fun s => { s with pos := s.pos + 1 }

private def fail {α} (msg : String) : P α := do throw ⟨← line, msg⟩

private def isSym (s : String) : P Bool := return (← peek) == .sym s
private def isKw (s : String) : P Bool := return (← peek) == .ident s

private def expectSym (s : String) : P Unit := do
  if ← isSym s then advance else fail s!"expected '{s}', found {(← peek).show}"

private def expectKw (s : String) : P Unit := do
  if ← isKw s then advance else fail s!"expected '{s}', found {(← peek).show}"

private def acceptSym (s : String) : P Bool := do
  if ← isSym s then advance; return true else return false

private def acceptKw (s : String) : P Bool := do
  if ← isKw s then advance; return true else return false

private def keywords : List String :=
  ["module", "endmodule", "input", "output", "inout", "wire", "reg", "logic", "assign",
   "always", "always_ff", "always_comb", "always_latch", "initial", "begin", "end", "if",
   "else", "case", "casez", "casex", "endcase", "default", "posedge", "negedge", "or",
   "signed", "unsigned", "parameter", "localparam", "assert", "assume", "cover", "property",
   "generate", "endgenerate", "function", "endfunction", "task", "for", "while", "integer",
   "genvar", "automatic", "interface", "typedef", "struct", "enum", "import", "export"]

private def ident : P String := do
  match ← peek with
  | .ident s =>
      if keywords.contains s then fail s!"expected an identifier, found keyword '{s}'"
      advance; return s
  | t => fail s!"expected an identifier, found {t.show}"

/-! ## Numbers -/

private def digitVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- Interpret a numeric literal's text (IEEE 1800 §5.7.1). -/
def parseNumber (ln : Nat) (text : String) : Except Err SExpr := do
  let t := text.replace " " ""
  if t == "'0" then return .fill false
  if t == "'1" then return .fill true
  match t.splitOn "'" with
  | [dec] =>
      let ds := dec.replace "_" ""
      match ds.toNat? with
      | some v => return .lit { size := none, signed := true, value := v }
      | none => throw ⟨ln, s!"bad number '{text}'"⟩
  | [sz, rest] =>
      let size ← if sz.isEmpty then pure none else
        match (sz.replace "_" "").toNat? with
        | some 0 => throw ⟨ln, s!"zero-width literal '{text}'"⟩
        | some v => pure (some v)
        | none => throw ⟨ln, s!"bad literal size in '{text}'"⟩
      let cs := rest.toList
      let (signed, cs) := match cs with
        | c :: r => if c == 's' || c == 'S' then (true, r) else (false, cs)
        | [] => (false, cs)
      let (base, cs) ← match cs with
        | c :: r =>
          match c.toLower with
          | 'h' => pure (16, r) | 'b' => pure (2, r) | 'o' => pure (8, r) | 'd' => pure (10, r)
          | _ => throw ⟨ln, s!"bad base in '{text}'"⟩
        | [] => throw ⟨ln, s!"bad literal '{text}'"⟩
      let cs := cs.filter (· != '_')
      if cs.isEmpty then throw ⟨ln, s!"literal without digits '{text}'"⟩
      let isX (c : Char) := c == 'x' || c == 'X' || c == 'z' || c == 'Z' || c == '?'
      let bitsPer := match base with | 16 => 4 | 8 => 3 | 2 => 1 | _ => 0
      if base == 10 then
        if cs.any isX then
          if cs.length != 1 then throw ⟨ln, s!"partial x in decimal literal '{text}'"⟩
          let w := size.getD 32
          return .lit { size, signed, value := 0, xmask := 2 ^ w - 1 }
        let mut v := 0
        for c in cs do
          match digitVal c with
          | some d => if d < 10 then v := v * 10 + d else throw ⟨ln, s!"bad digit in '{text}'"⟩
          | none => throw ⟨ln, s!"bad digit in '{text}'"⟩
        return .lit { size, signed, value := v }
      let mut v := 0
      let mut xm := 0
      for c in cs do
        v := v * 2 ^ bitsPer
        xm := xm * 2 ^ bitsPer
        if isX c then xm := xm + (2 ^ bitsPer - 1)
        else match digitVal c with
          | some d => if d < base then v := v + d else throw ⟨ln, s!"bad digit in '{text}'"⟩
          | none => throw ⟨ln, s!"bad digit in '{text}'"⟩
      -- a leading x digit extends to the full size (§5.7.1)
      let w := size.getD 32
      let given := bitsPer * cs.length
      if cs.head?.any isX && w > given then
        xm := xm + (2 ^ w - 2 ^ given)
      return .lit { size, signed, value := v % 2 ^ w, xmask := xm % 2 ^ w }
  | _ => throw ⟨ln, s!"bad literal '{text}'"⟩

/-! ## Expressions -/

private def binOpOf : Tok → Option (SBinOp × Nat)
  | .sym "*" => some (.mul, 10) | .sym "/" => some (.div, 10) | .sym "%" => some (.mod, 10)
  | .sym "+" => some (.add, 9) | .sym "-" => some (.sub, 9)
  | .sym "<<" => some (.shl, 8) | .sym ">>" => some (.shr, 8)
  | .sym "<<<" => some (.ashl, 8) | .sym ">>>" => some (.ashr, 8)
  | .sym "<" => some (.lt, 7) | .sym "<=" => some (.le, 7)
  | .sym ">" => some (.gt, 7) | .sym ">=" => some (.ge, 7)
  | .sym "==" => some (.eq, 6) | .sym "!=" => some (.ne, 6)
  | .sym "===" => some (.ceq, 6) | .sym "!==" => some (.cne, 6)
  | .sym "&" => some (.and, 5)
  | .sym "^" => some (.xor, 4) | .sym "~^" => some (.xnor, 4) | .sym "^~" => some (.xnor, 4)
  | .sym "|" => some (.or, 3)
  | .sym "&&" => some (.land, 2)
  | .sym "||" => some (.lor, 1)
  | _ => none

private def unOpOf : Tok → Option SUnOp
  | .sym "+" => some .plus | .sym "-" => some .neg | .sym "~" => some .not | .sym "!" => some .lnot
  | .sym "&" => some .redAnd | .sym "~&" => some .redNand | .sym "|" => some .redOr
  | .sym "~|" => some .redNor | .sym "^" => some .redXor | .sym "~^" => some .redXnor
  | .sym "^~" => some .redXnor
  | _ => none

mutual
/-- `expr := cond` with the conditional operator lowest and right-associative. -/
partial def parseExpr : P SExpr := do
  let c ← parseBin 1
  if ← acceptSym "?" then
    let t ← parseExpr
    expectSym ":"
    let e ← parseExpr
    return .cond c t e
  return c

partial def parseBin (minPrec : Nat) : P SExpr := do
  let mut lhs ← parseUnary
  repeat
    match binOpOf (← peek) with
    | some (op, p) =>
        if p < minPrec then break
        advance
        let rhs ← parseBin (p + 1)
        lhs := .binary op lhs rhs
    | none => break
  return lhs

partial def parseUnary : P SExpr := do
  match unOpOf (← peek) with
  | some op => advance; return .unary op (← parseUnary)
  | none => parsePostfix

partial def parseList (close : String) : P (List SExpr) := do
  let mut es := #[← parseExpr]
  while ← acceptSym "," do es := es.push (← parseExpr)
  expectSym close
  return es.toList

partial def parseSelects (base : SExpr) : P SExpr := do
  let mut e := base
  while ← acceptSym "[" do
    let a ← parseExpr
    if ← acceptSym ":" then
      let b ← parseExpr
      expectSym "]"
      e := .range e a b
    else if ← acceptSym "+:" then
      let b ← parseExpr
      expectSym "]"
      e := .indexed e a b true
    else if ← acceptSym "-:" then
      let b ← parseExpr
      expectSym "]"
      e := .indexed e a b false
    else
      expectSym "]"
      e := .index e a
  return e

partial def parsePostfix : P SExpr := do
  let ln ← line
  match ← peek with
  | .num s =>
      advance
      let n ← parseNumber ln s
      -- size cast `N'(e)` (IEEE 1800 §6.24.1)
      if ← acceptSym "'(" then
        let e ← parseExpr
        expectSym ")"
        return .call "$cast" [n, e]
      return n
  | .str s => advance; return .call "$string" [.ident s]
  | .ident _ => let n ← ident; parseSelects (.ident n)
  | .sys s =>
      advance
      expectSym "("
      let args ← parseList ")"
      return .call s args
  | .sym "(" =>
      advance
      let e ← parseExpr
      expectSym ")"
      return e
  | .sym "'{" =>
      advance
      return .pattern (← parseList "}")
  | .sym "{" =>
      advance
      let first ← parseExpr
      if ← acceptSym "{" then
        let es ← parseList "}"
        expectSym "}"
        return .repl first es
      let mut es := #[first]
      while ← acceptSym "," do es := es.push (← parseExpr)
      expectSym "}"
      return .concat es.toList
  | t => fail s!"expected an expression, found {t.show}"
end

/-- An assignment target: an identifier with selects, or a concatenation. -/
private partial def parseLhs : P SExpr := do
  if ← acceptSym "{" then
    let mut es := #[← parseLhs]
    while ← acceptSym "," do es := es.push (← parseLhs)
    expectSym "}"
    return .concat es.toList
  let n ← ident
  parseSelects (.ident n)

/-! ## Statements -/

partial def parseStmt : P SStmt := do
  let ln ← line
  let s ← match ← peek with
    | .ident "begin" =>
        advance
        if ← acceptSym ":" then let _ ← ident
        let mut ss := #[]
        while !(← isKw "end") do
          if (← peek) == .eof then fail "unterminated 'begin'"
          ss := ss.push (← parseStmt)
        advance
        pure (SStmt.block ss.toList)
    | .ident "if" =>
        advance
        expectSym "("
        let c ← parseExpr
        expectSym ")"
        let t ← parseStmt
        if ← acceptKw "else" then pure (.ifElse c t (some (← parseStmt)))
        else pure (.ifElse c t none)
    | .ident "case" =>
        advance
        expectSym "("
        let e ← parseExpr
        expectSym ")"
        let mut items := #[]
        while !(← isKw "endcase") do
          if (← peek) == .eof then fail "unterminated 'case'"
          if ← acceptKw "default" then
            let _ ← acceptSym ":"
            items := items.push ([], ← parseStmt)
          else
            let mut labels := #[← parseExpr]
            while ← acceptSym "," do labels := labels.push (← parseExpr)
            expectSym ":"
            items := items.push (labels.toList, ← parseStmt)
        advance
        pure (.case e items.toList)
    | .sym ";" => advance; pure .empty
    | .ident "casez" | .ident "casex" | .ident "for" | .ident "while" | .ident "repeat" |
      .ident "forever" | .ident "fork" =>
        fail s!"unsupported statement '{(← peek).show}' (outside firtool's subset)"
    | .sys s => fail s!"unsupported system task '{s}' in a procedural block"
    | _ =>
        let lhs ← parseLhs
        let blocking ← if ← acceptSym "<=" then pure false
          else if ← acceptSym "=" then pure true
          else fail s!"expected '<=' or '=', found {(← peek).show}"
        let rhs ← parseExpr
        expectSym ";"
        pure (.assign lhs rhs blocking)
  return .at ln s

/-! ## Module items -/

private def parseRange : P Range := do
  expectSym "["
  let a ← parseExpr
  expectSym ":"
  let b ← parseExpr
  expectSym "]"
  return ⟨a, b⟩

private def parseRanges : P (List Range) := do
  let mut rs := #[]
  while ← isSym "[" do rs := rs.push (← parseRange)
  return rs.toList

/-- Skip to the `;` that ends a concurrent assertion, returning its text. -/
private def skipMonitor : P String := do
  let mut depth : Nat := 0
  let mut parts : Array String := #[]
  repeat
    let t ← peek
    match t with
    | .eof => fail "unterminated assertion"
    | .sym ";" => if depth == 0 then advance; break
    | .sym "(" => depth := depth + 1
    | .sym ")" => depth := depth - 1
    | _ => pure ()
    if t == .ident "else" && depth == 0 then
      -- the action block (`$error(...)`) is not part of the property
      parts := parts.push "else …"
      while !(← isSym ";") || depth != 0 do
        match ← peek with
        | .sym "(" => depth := depth + 1
        | .sym ")" => depth := depth - 1
        | .eof => fail "unterminated assertion"
        | _ => pure ()
        advance
      advance
      break
    parts := parts.push (match t with
      | .ident s => s | .sys s => s | .num s => s | .sym s => s | .str s => s!"\"{s}\"" | .eof => "")
    advance
  return " ".intercalate parts.toList

private def parseDeclNames (kind : String) (signed : Bool) (packed : List Range) :
    P (List SItem) := do
  let mut out := #[]
  repeat
    let n ← ident
    let unpacked ← parseRanges
    let init ← if ← acceptSym "=" then pure (some (← parseExpr)) else pure none
    out := out.push (.decl kind signed packed n unpacked init)
    if !(← acceptSym ",") then break
  expectSym ";"
  return out.toList

private def parseItem : P (List SItem) := do
  match ← peek with
  | .ident "wire" | .ident "reg" | .ident "logic" =>
      let kind := match ← peek with | .ident k => k | _ => ""
      advance
      if kind == "wire" then let _ ← acceptKw "logic"
      let signed ← acceptKw "signed"
      let packed ← parseRanges
      parseDeclNames kind signed packed
  | .ident "assign" =>
      advance
      let lhs ← parseLhs
      expectSym "="
      let rhs ← parseExpr
      expectSym ";"
      return [.assign lhs rhs]
  | .ident "always_comb" =>
      advance
      return [.alwaysComb (← parseStmt)]
  | .ident "always" | .ident "always_ff" =>
      advance
      expectSym "@"
      if ← acceptSym "*" then return [.alwaysComb (← parseStmt)]
      expectSym "("
      if ← acceptSym "*" then
        expectSym ")"
        return [.alwaysComb (← parseStmt)]
      let mut evs := #[]
      repeat
        let edge ← if ← acceptKw "posedge" then pure Edge.posedge
          else if ← acceptKw "negedge" then pure Edge.negedge
          else fail s!"only edge-triggered 'always' blocks are in the subset, found {(← peek).show}"
        evs := evs.push (edge, ← ident)
        if !(← acceptKw "or") && !(← acceptSym ",") then break
      expectSym ")"
      return [.always evs.toList (← parseStmt)]
  | .ident "parameter" | .ident "localparam" =>
      advance
      let _ ← parseRanges
      let n ← ident
      expectSym "="
      let v ← parseExpr
      expectSym ";"
      return [.param n v]
  | .ident "assert" | .ident "assume" | .ident "cover" => return [.monitor (← skipMonitor)]
  | .ident s =>
      if keywords.contains s then fail s!"unsupported module item '{s}' (outside firtool's subset)"
      -- label of a concurrent assertion
      if (← peekAt 1) == .sym ":" then return [.monitor (← skipMonitor)]
      -- instance: Module [#(.P(v), …)] name (.port(expr), …);
      let m ← ident
      let mut params := #[]
      if ← acceptSym "#" then
        expectSym "("
        if !(← isSym ")") then
          repeat
            expectSym "."
            let p ← ident
            expectSym "("
            let v ← parseExpr
            expectSym ")"
            params := params.push (p, v)
            if !(← acceptSym ",") then break
        expectSym ")"
      let n ← ident
      expectSym "("
      let mut conns := #[]
      if !(← isSym ")") then
        repeat
          expectSym "."
          let f ← ident
          expectSym "("
          let a ← if ← isSym ")" then pure none else pure (some (← parseExpr))
          expectSym ")"
          conns := conns.push ⟨f, a⟩
          if !(← acceptSym ",") then break
      expectSym ")"
      expectSym ";"
      return [.inst m params.toList n conns.toList]
  | t => fail s!"unexpected {t.show} in module body"

private def parsePorts : P (List PortDecl) := do
  expectSym "("
  if ← acceptSym ")" then return []
  let mut ps : Array PortDecl := #[]
  let mut dir := SDir.input
  let mut kind := ""
  let mut signed := false
  let mut packed : List Range := []
  let mut haveDir := false
  repeat
    let ln ← line
    let d ← if ← acceptKw "input" then pure (some SDir.input)
      else if ← acceptKw "output" then pure (some SDir.output)
      else if ← acceptKw "inout" then pure (some SDir.inout) else pure none
    let k ← if ← acceptKw "wire" then pure (some "wire")
      else if ← acceptKw "reg" then pure (some "reg")
      else if ← acceptKw "logic" then pure (some "logic") else pure none
    let s ← acceptKw "signed"
    let r ← parseRanges
    match d with
    | some d => dir := d; haveDir := true; kind := k.getD ""; signed := s; packed := r
    | none =>
        if !haveDir then fail "first port has no direction (non-ANSI port lists are not in the subset)"
        -- no direction: inherit it; a new type or range replaces the old one
        if k.isSome || s || !r.isEmpty then kind := k.getD ""; signed := s; packed := r
    let n ← ident
    ps := ps.push { dir, kind, signed, packed, name := n, line := ln }
    if !(← acceptSym ",") then break
  expectSym ")"
  return ps.toList

private def parseHeaderParams : P (List (String × Option Range × SExpr)) := do
  if !(← acceptSym "#") then return []
  expectSym "("
  let mut ps := #[]
  repeat
    let _ ← acceptKw "parameter"
    let r ← if ← isSym "[" then pure (some (← parseRange)) else pure none
    let n ← ident
    expectSym "="
    let v ← parseExpr
    ps := ps.push (n, r, v)
    if !(← acceptSym ",") then break
  expectSym ")"
  return ps.toList

def parseModule : P SModule := do
  let ln ← line
  expectKw "module"
  let name ← ident
  let params ← parseHeaderParams
  let ports ← parsePorts
  expectSym ";"
  let mut items := #[]
  while !(← isKw "endmodule") do
    if (← peek) == .eof then fail s!"module '{name}' has no 'endmodule'"
    let l ← line
    for it in ← parseItem do items := items.push (l, it)
  advance
  return { name, params, ports, items := items.toList, line := ln }

/-- Parse a whole source file into its modules. -/
def parseFile (src : String) (defines : List String := ["SYNTHESIS"]) : Except Err (List SModule) := do
  let toks ← lex src defines
  let go : P (List SModule) := do
    let mut ms := #[]
    while (← peek) != .eof do ms := ms.push (← parseModule)
    return ms.toList
  return (← go.run ⟨toks, 0⟩).1

end VB.Parse
