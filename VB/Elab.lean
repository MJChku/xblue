-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import Std.Data.HashMap
import VB.Parse.Parser
import VB.Sched

/-!
# Elaboration: `VB.Parse` syntax → `VB.Module`

Resolves parameters, declarations, widths and signedness, and produces the
width-indexed AST of `VB.Syntax`.

Expressions follow IEEE 1800-2017 §11.6–11.8:

* `selfTy e` is the self-determined width and signedness of `e`
  (Table 11-21 and §11.8.1);
* `elabAt e w s` elaborates `e` in a context of width `w` (at least its
  self-determined width) and signedness `s`: context-determined operands
  are elaborated at `(w, s)`, self-determined ones at their own type, and
  every leaf is extended to `w` (sign-extended iff `s`, §11.8.2), with the
  extension an explicit `zext`/`sext` node;
* an assignment elaborates its right-hand side at
  `max(width(lhs), self width(rhs))` and truncates to the target (§10.7).

Variables written by a clocked block are registers; an unpacked array
written by a clocked block is a memory; any other unpacked array is
flattened into one vector (element at the left bound most significant).
-/

namespace VB.Elab

open VB.Parse

/-- A parameter value. -/
inductive PVal where
  | int (v : Int) (width : Option Nat) (signed : Bool)
  | str (s : String)
  deriving Repr, BEq, Inhabited

def PVal.key : PVal → String
  | .int v _ _ => toString v
  | .str s => s

/-- What a name denotes inside a module. -/
inductive Sym where
  /-- a variable with its width, signedness and dimensions (outermost first) -/
  | var (id : Nat) (width : Nat) (signed : Bool) (dims : List (Int × Int))
  /-- a memory: word width, word dimensions, address range -/
  | mem (id : Nat) (width : Nat) (dims : List (Int × Int)) (lo hi : Int)
  | param (v : PVal)
  deriving Inhabited

structure GS where
  srcs : Std.HashMap String SModule
  done : Std.HashMap String Module := {}
  order : Array String := #[]
  active : List String := []

abbrev GM := StateT GS (Except String)

structure MS where
  mod : String
  vars : Array VarDecl := #[]
  mems : Array MemDecl := #[]
  syms : Std.HashMap String Sym := {}
  comb : Array CombItem := #[]
  seq : Array SeqBlock := #[]
  insts : Array Inst := #[]
  inputs : Array Nat := #[]
  outputs : Array Nat := #[]
  notes : Array String := #[]
  line : Nat := 0

abbrev M := StateT MS GM

def err {α : Type} (msg : String) : M α := do
  let s ← get
  throw s!"{s.mod}:{s.line}: {msg}"

instance {w : Nat} : Inhabited (Expr w) := ⟨.const 0⟩

def lookup (n : String) : M Sym := do
  match (← get).syms[n]? with
  | some s => return s
  | none => err s!"undeclared identifier '{n}'"

/-! ## Constant expressions -/

def clog2 (n : Int) : Int := Id.run do
  let mut k : Nat := 0
  while (2 : Int) ^ k < n do k := k + 1
  return k

/-- Evaluate a constant (parameter) expression. -/
partial def cval (e : SExpr) : M PVal := do
  let int (v : Int) : PVal := .int v none true
  let num (e : SExpr) : M Int := do
    match ← cval e with
    | .int v _ _ => pure v
    | .str _ => err "string in an arithmetic constant expression"
  match e with
  | .lit l => return .int l.value l.size l.signed
  | .call "$string" [.ident s] => return .str s
  | .ident n =>
      match ← lookup n with
      | .param v => return v
      | _ => err s!"'{n}' is not a constant"
  | .unary .neg a => return int (- (← num a))
  | .unary .plus a => return int (← num a)
  | .unary .lnot a => return int (if (← num a) == 0 then 1 else 0)
  | .binary op a b =>
      let x ← num a
      let y ← num b
      let r : Int := match op with
        | .add => x + y | .sub => x - y | .mul => x * y
        | .div => if y == 0 then 0 else x.tdiv y
        | .mod => if y == 0 then 0 else x.tmod y
        | .shl | .ashl => x * 2 ^ y.toNat | .shr | .ashr => x / 2 ^ y.toNat
        | .lt => if x < y then 1 else 0 | .le => if x ≤ y then 1 else 0
        | .gt => if x > y then 1 else 0 | .ge => if x ≥ y then 1 else 0
        | .eq | .ceq => if x == y then 1 else 0 | .ne | .cne => if x != y then 1 else 0
        | .land => if x != 0 && y != 0 then 1 else 0 | .lor => if x != 0 || y != 0 then 1 else 0
        | .and => Int.ofNat (x.toNat &&& y.toNat) | .or => Int.ofNat (x.toNat ||| y.toNat)
        | .xor => Int.ofNat (x.toNat ^^^ y.toNat) | .xnor => 0
      return int r
  | .cond c t f => if (← num c) != 0 then cval t else cval f
  | .call "$clog2" [a] => return int (clog2 (← num a))
  | _ => err "unsupported constant expression"

def cint (e : SExpr) : M Int := do
  match ← cval e with
  | .int v _ _ => return v
  | .str _ => err "expected an integer constant"

def cnat (e : SExpr) : M Nat := do
  let v ← cint e
  if v < 0 then err s!"negative constant {v}" else return v.toNat

def dimsOf (rs : List Range) : M (List (Int × Int)) :=
  rs.mapM fun r => return (← cint r.msb, ← cint r.lsb)

def dimLen (d : Int × Int) : Nat := (d.1 - d.2).natAbs + 1
def dimsWidth (ds : List (Int × Int)) : Nat := ds.foldl (fun a d => a * dimLen d) 1

/-! ## Expression helpers -/

/-- Extend or truncate to `w`, sign-extending iff `s`. -/
def ext {v : Nat} (e : Expr v) (w : Nat) (s : Bool) : Expr w :=
  if h : v = w then h ▸ e else if s then .sext w e else .zext w e

def _root_.VB.AnyExpr.to (a : AnyExpr) (w : Nat) (s : Bool := false) : Expr w := ext a.e w s

def _root_.VB.AnyExpr.cat (a b : AnyExpr) : AnyExpr := ⟨a.w + b.w, .concat a.e b.e⟩

def bitsFor (n : Nat) : Nat := Nat.log2 n + 1

/-- A bit offset into a value: static or computed. -/
inductive Off where
  | stat (n : Int)
  | dyn (e : AnyExpr)

def Off.add (o : Off) (k : Int) (bound : Nat) : Off :=
  match o with
  | .stat n => .stat (n + k)
  | .dyn e =>
      if k == 0 then .dyn e else
      let w := max e.w (bitsFor bound) + 2
      .dyn ⟨w, .bin .add (e.to w) (.const (BitVec.ofInt w k))⟩

/-- `o + p * k` where `p` is a run-time position. -/
def Off.addDyn (o : Off) (p : AnyExpr) (k : Nat) (bound : Nat) : Off :=
  let w := max p.w (bitsFor bound) + bitsFor k + 2
  let pk : Expr w := if k == 1 then p.to w else .bin .mul (p.to w) (.const (BitVec.ofNat w k))
  match o with
  | .stat n => .dyn ⟨w, if n == 0 then pk else .bin .add pk (.const (BitVec.ofInt w n))⟩
  | .dyn e =>
      let w' := max w e.w + 1
      .dyn ⟨w', .bin .add (ext pk w' false) (e.to w')⟩

inductive Root where
  | var (id : Nat) (width : Nat)
  | mem (id : Nat) (width : Nat) (addr : AnyExpr)

/-- A selected piece of a variable or memory word. -/
structure Sel where
  root : Root
  off : Off
  width : Nat
  dims : List (Int × Int)
  signed : Bool

def Root.width : Root → Nat
  | .var _ w => w
  | .mem _ w _ => w

def Root.expr : Root → AnyExpr
  | .var x w => ⟨w, .var x w⟩
  | .mem m w a => ⟨w, .mem m w a.e⟩

def Sel.read (s : Sel) : AnyExpr :=
  let base := s.root.expr
  match s.off with
  | .stat n =>
      if n == 0 && s.width == base.w then base
      else if n < 0 then ⟨s.width, .const 0⟩
      else ⟨s.width, .extract n.toNat s.width base.e⟩
  | .dyn o => ⟨s.width, .dynExtract s.width base.e o.e⟩

/-! ## Expressions (§11.6–11.8) -/

/-- Position of index `i` in a dimension `(left, right)`, counting from the
    least significant element. -/
def posOf (d : Int × Int) (i : Int) : Int := if d.1 ≥ d.2 then i - d.2 else d.2 - i

mutual

/-- Self-determined width and signedness. -/
partial def selfTy (e : SExpr) : M (Nat × Bool) := do
  match e with
  | .lit l => return (l.size.getD (max 32 (bitsFor l.value)), l.signed)
  | .fill _ => return (1, false)
  | .ident n =>
      match ← lookup n with
      | .var _ w s _ => return (w, s)
      | .param (.int v w s) => return (w.getD (max 32 (bitsFor v.natAbs + 1)), s)
      | .param (.str _) => err s!"string parameter '{n}' in an expression"
      | .mem .. => err s!"memory '{n}' used without an index"
  | .index .. | .range .. | .indexed .. =>
      let s ← sel e
      return (s.width, false)
  | .unary op a =>
      match op with
      | .plus | .neg | .not => selfTy a
      | _ => return (1, false)
  | .binary op a b =>
      match op with
      | .add | .sub | .mul | .div | .mod | .and | .or | .xor | .xnor =>
          let (wa, sa) ← selfTy a
          let (wb, sb) ← selfTy b
          return (max wa wb, sa && sb)
      | .shl | .shr | .ashl | .ashr => selfTy a
      | _ => return (1, false)
  | .cond _ t f =>
      let (wt, st) ← selfTy t
      let (wf, sf) ← selfTy f
      return (max wt wf, st && sf)
  | .concat es =>
      let ws ← es.mapM selfTy
      return (ws.foldl (fun a p => a + p.1) 0, false)
  | .repl n es =>
      let k ← cnat n
      let ws ← es.mapM selfTy
      return (k * ws.foldl (fun a p => a + p.1) 0, false)
  | .call "$cast" [n, a] => return (← cnat n, (← selfTy a).2)
  | .call "$signed" [a] => return ((← selfTy a).1, true)
  | .call "$unsigned" [a] => return ((← selfTy a).1, false)
  | .call "$clog2" _ => return (32, true)
  | .call f _ => err s!"unsupported function '{f}'"
  | .pattern _ => err "assignment pattern outside a declaration"

/-- Elaborate in its own (self-determined) type. -/
partial def elabSelf (e : SExpr) : M (AnyExpr × Bool) := do
  let (w, s) ← selfTy e
  return (⟨w, ← elabAt e w s⟩, s)

/-- A 1-bit truth value (`e != 0`). -/
partial def truthy (e : SExpr) : M (Expr 1) := do
  let (a, _) ← elabSelf e
  if h : a.w = 1 then return h ▸ a.e else return .red .or a.e

/-- Elaborate in a context of width `w` and signedness `s`. -/
partial def elabAt (e : SExpr) (w : Nat) (s : Bool) : M (Expr w) := do
  match e with
  | .lit l =>
      let (sw, _) ← selfTy e
      return ext (.const (BitVec.ofNat sw l.value) : Expr sw) w s
  | .fill one => return .const (if one then BitVec.allOnes w else 0)
  | .ident n =>
      match ← lookup n with
      | .var x vw _ _ => return ext (.var x vw) w s
      | .param (.int v pw _) =>
          let sw := pw.getD (max 32 (bitsFor v.natAbs + 1))
          return ext (.const (BitVec.ofInt sw v) : Expr sw) w s
      | _ => err s!"'{n}' cannot be used as a value"
  | .index .. | .range .. | .indexed .. =>
      let sl ← sel e
      return (sl.read).to w s
  | .unary op a =>
      match op with
      | .plus => elabAt a w s
      | .neg => return .un .neg (← elabAt a w s)
      | .not => return .un .not (← elabAt a w s)
      | .lnot => return ext (.un .not (← truthy a)) w false
      | .redAnd => return ext (.red .and (← elabSelf a).1.e) w false
      | .redOr => return ext (.red .or (← elabSelf a).1.e) w false
      | .redXor => return ext (.red .xor (← elabSelf a).1.e) w false
      | .redNand => return ext (.un .not (.red .and (← elabSelf a).1.e)) w false
      | .redNor => return ext (.un .not (.red .or (← elabSelf a).1.e)) w false
      | .redXnor => return ext (.un .not (.red .xor (← elabSelf a).1.e)) w false
  | .binary op a b =>
      let ctx (f : Expr w → Expr w → Expr w) : M (Expr w) := do
        return f (← elabAt a w s) (← elabAt b w s)
      let cmp (op : CmpOp) (swap : Bool) : M (Expr w) := do
        let (wa, sa) ← selfTy a
        let (wb, sb) ← selfTy b
        let cw := max wa wb
        let cs := sa && sb
        let x ← elabAt a cw cs
        let y ← elabAt b cw cs
        return ext (if swap then Expr.cmp op y x else Expr.cmp op x y) w false
      let shift (op : ShOp) : M (Expr w) := do
        let x ← elabAt a w s
        let (n, _) ← elabSelf b
        return .shift op x n.e
      match op with
      | .add => ctx (.bin .add) | .sub => ctx (.bin .sub) | .mul => ctx (.bin .mul)
      | .div => ctx (.bin (if s then .sdiv else .udiv))
      | .mod => ctx (.bin (if s then .srem else .umod))
      | .and => ctx (.bin .and) | .or => ctx (.bin .or) | .xor => ctx (.bin .xor)
      | .xnor => ctx fun x y => .un .not (.bin .xor x y)
      | .shl | .ashl => shift .shl
      | .shr => shift .lshr
      | .ashr => shift (if s then .ashr else .lshr)
      | .eq | .ceq => cmp .eq false
      | .ne | .cne => cmp .ne false
      | .lt => cmp (if (← selfTy a).2 && (← selfTy b).2 then .slt else .ult) false
      | .le => cmp (if (← selfTy a).2 && (← selfTy b).2 then .sle else .ule) false
      | .gt => cmp (if (← selfTy a).2 && (← selfTy b).2 then .slt else .ult) true
      | .ge => cmp (if (← selfTy a).2 && (← selfTy b).2 then .sle else .ule) true
      | .land => return ext (.bin .and (← truthy a) (← truthy b)) w false
      | .lor => return ext (.bin .or (← truthy a) (← truthy b)) w false
  | .cond c t f => return .mux (← truthy c) (← elabAt t w s) (← elabAt f w s)
  | .concat es =>
      let parts ← es.mapM fun x => return (← elabSelf x).1
      return (catAll parts).to w false
  | .repl n es =>
      let k ← cnat n
      let parts ← es.mapM fun x => return (← elabSelf x).1
      let c := catAll parts
      return (⟨c.w * k, .repl k c.e⟩ : AnyExpr).to w false
  | .call "$cast" [n, a] =>
      -- the operand as if assigned to an `n`-bit variable; signedness unchanged
      let k ← cnat n
      let (wa, sa) ← selfTy a
      let x ← elabAt a (max k wa) sa
      return ext (ext x k false : Expr k) w s
  | .call "$signed" [a] => return (← elabSelf a).1.to w s
  | .call "$unsigned" [a] => return (← elabSelf a).1.to w s
  | .call "$clog2" [a] => return .const (BitVec.ofInt w (clog2 (← cint a)))
  | .call f _ => err s!"unsupported function '{f}'"
  | .pattern _ => err "assignment pattern outside a declaration"

/-- `{a, b, …}` with the first part most significant. -/
partial def catAll : List AnyExpr → AnyExpr
  | [] => ⟨0, .const 0#0⟩
  | [a] => a
  | a :: rest => a.cat (catAll rest)

/-- Resolve a select chain (`x[i]`, `x[a:b]`, `x[b +: w]`, `m[a][i]`, …). -/
partial def sel (e : SExpr) : M Sel := do
  match e with
  | .ident n =>
      match ← lookup n with
      | .var x w s ds => return { root := .var x w, off := .stat 0, width := w, dims := ds, signed := s }
      | .mem .. => err s!"memory '{n}' used without an index"
      | .param _ => err s!"cannot select from parameter '{n}'"
  | .index (.ident n) i =>
      match ← lookup n with
      | .mem m w ds lo _ =>
          let (a, _) ← elabSelf i
          let addr : AnyExpr := if lo == 0 then a else
            let aw := max a.w (bitsFor lo.natAbs) + 2
            ⟨aw, .bin .sub (a.to aw) (.const (BitVec.ofInt aw lo))⟩
          return { root := .mem m w addr, off := .stat 0, width := w, dims := ds, signed := false }
      | _ => selIndex (← sel (.ident n)) i
  | .index b i => selIndex (← sel b) i
  | .range b hi lo =>
      let s ← sel b
      match s.dims with
      | [] => err "part-select of a scalar"
      | d :: rest =>
          let ew := dimsWidth rest
          let ph := posOf d (← cint hi)
          let pl := posOf d (← cint lo)
          let n := (ph - pl).natAbs + 1
          return { s with off := s.off.add (min ph pl * ew) s.root.width, width := n * ew,
                          dims := ((n : Int) - 1, 0) :: rest, signed := false }
  | .indexed b base cnt up =>
      let s ← sel b
      let n ← cnat cnt
      match s.dims with
      | [] => err "part-select of a scalar"
      | d :: rest =>
          let ew := dimsWidth rest
          let dims := ((n : Int) - 1, 0) :: rest
          match ← cvalOpt base with
          | some bi =>
              let minIdx : Int := if up then bi else bi - (n - 1)
              let maxIdx : Int := if up then bi + (n - 1) else bi
              let lowPos := posOf d (if d.1 ≥ d.2 then minIdx else maxIdx)
              return { s with off := s.off.add (lowPos * ew) s.root.width, width := n * ew,
                              dims, signed := false }
          | none =>
              if d.1 < d.2 then err "run-time indexed part-select of an ascending range"
              let (p, _) ← elabSelf base
              let shift : Int := if up then -d.2 else -(d.2 + (n - 1))
              let o := s.off.addDyn p ew s.root.width
              return { s with off := o.add (shift * ew) s.root.width, width := n * ew, dims,
                              signed := false }
  | _ => err "not a variable or a select of one"

partial def selIndex (s : Sel) (i : SExpr) : M Sel := do
  match s.dims with
  | [] => err "bit-select of a scalar"
  | d :: rest =>
      let ew := dimsWidth rest
      match ← cvalOpt i with
      | some k =>
          let p := posOf d k
          let p := if p < 0 || p ≥ dimLen d then (s.root.width : Int) else p
          return { s with off := s.off.add (p * ew) s.root.width, width := ew, dims := rest,
                          signed := false }
      | none =>
          let (p, _) ← elabSelf i
          let o := if d.1 ≥ d.2 then
              (s.off.addDyn p ew s.root.width).add (-(d.2 * ew)) s.root.width
            else
              -- position `right - i`: `(-(i) + right) * ew`
              let w := max p.w (bitsFor d.2.natAbs) + 2
              s.off.addDyn ⟨w, .bin .sub (.const (BitVec.ofInt w d.2)) (p.to w)⟩ ew s.root.width
          return { s with off := o, width := ew, dims := rest, signed := false }

/-- The value of a constant expression, if it is one (no variables). -/
partial def cvalOpt (e : SExpr) : M (Option Int) := do
  if !(← isConst e) then return none
  return some (← cint e)

partial def isConst (e : SExpr) : M Bool := do
  match e with
  | .lit _ => return true
  | .ident n => return match (← get).syms[n]? with | some (.param _) => true | _ => false
  | .unary _ a => isConst a
  | .binary _ a b => return (← isConst a) && (← isConst b)
  | .cond c t f => return (← isConst c) && (← isConst t) && (← isConst f)
  | .call "$clog2" [a] => isConst a
  | _ => return false

end

/-- Elaborate `rhs` for assignment to a target of width `w` (§10.7). -/
def elabRhs (rhs : SExpr) (w : Nat) : M (Expr w) := do
  let (rw, rs) ← selfTy rhs
  let cw := max w rw
  let e ← elabAt rhs cw rs
  return ext e w false

/-- An assignment target. Concatenation targets give several, most
    significant first, with their widths. -/
partial def lvals (e : SExpr) : M (List LVal) := do
  match e with
  | .concat es => return (← es.mapM lvals).flatten
  | _ =>
      let s ← sel e
      match s.root, s.off with
      | .var x _, .stat n =>
          if n < 0 then err "assignment to an out-of-range select"
          return [.var x n.toNat s.width]
      | .var x _, .dyn o => return [.dyn x s.width o.e]
      | .mem m _ a, .stat n => return [.mem m a.e n.toNat s.width]
      | .mem .., .dyn _ => err "run-time bit-select of a memory word as a target"

/-- Assignments of `rhs` to `lhs` (several for a concatenation target). -/
def assigns (lhs rhs : SExpr) : M (List (LVal × AnyExpr)) := do
  let lvs ← lvals lhs
  let total := lvs.foldl (fun a l => a + l.width) 0
  let e ← elabRhs rhs total
  match lvs with
  | [lv] => return [(lv, ⟨total, e⟩)]
  | _ =>
      let (_, out) := lvs.foldl (fun (acc : Nat × List (LVal × AnyExpr)) lv =>
        let hi := acc.1
        let lo := hi - lv.width
        (lo, acc.2 ++ [(lv, ⟨lv.width, .extract lo lv.width e⟩)])) (total, [])
      return out

/-! ## Statements -/

partial def elabStmt (clocked : Bool) : SStmt → M Stmt
  | .at l s => do modify (fun st => { st with line := l }); elabStmt clocked s
  | .empty => return .skip
  | .block ss => do
      let xs ← ss.mapM (elabStmt clocked)
      return xs.foldr (fun a b => match b with | .skip => a | _ => .seq a b) .skip
  | .ifElse c t f => do
      let c ← truthy c
      let t ← elabStmt clocked t
      let f ← match f with | some f => elabStmt clocked f | none => pure .skip
      return .ite c t f
  | .case e items => do
      let labels := items.flatMap (·.1)
      let tys ← (e :: labels).mapM selfTy
      let cw := tys.foldl (fun a p => max a p.1) 0
      let cs := tys.all (·.2)
      let mut dflt : Stmt := .skip
      let mut arms : Array (Expr 1 × Stmt) := #[]
      for (ls, body) in items do
        let b ← elabStmt clocked body
        if ls.isEmpty then dflt := b
        else
          let x ← elabAt e cw cs
          let mut c : Option (Expr 1) := none
          for l in ls do
            let y ← elabAt l cw cs
            let t : Expr 1 := .cmp .eq x y
            c := some (match c with | some c => .bin .or c t | none => t)
          arms := arms.push (c.getD (.const 0), b)
      return arms.foldr (fun (c, b) rest => .ite c b rest) dflt
  | .assign lhs rhs blocking => do
      if clocked && blocking then err "blocking assignment in a clocked block (outside the subset)"
      if !clocked && !blocking then err "nonblocking assignment in always_comb (outside the subset)"
      let xs ← assigns lhs rhs
      for (lv, _) in xs do
        if let .mem .. := lv then
          if blocking then err "blocking assignment to a memory"
      return xs.foldr (fun (lv, a) rest =>
        let s : Stmt := .assign (!blocking) lv a.e
        match rest with | .skip => s | _ => .seq s rest) .skip

/-! ## Modules -/

/-- Names assigned in clocked blocks (the base identifier of each target). -/
partial def baseName : SExpr → Option String
  | .ident n => some n
  | .index b _ | .range b _ _ | .indexed b _ _ _ => baseName b
  | _ => none

partial def stmtTargets : SStmt → List String
  | .at _ s => stmtTargets s
  | .block ss => ss.flatMap stmtTargets
  | .ifElse _ t f => stmtTargets t ++ (f.map stmtTargets).getD []
  | .case _ items => items.flatMap (stmtTargets ·.2)
  | .assign (.concat es) _ _ => es.filterMap baseName
  | .assign l _ _ => (baseName l).toList
  | .empty => []

def addVar (name : String) (width : Nat) (signed : Bool) (dims : List (Int × Int)) (isState : Bool) :
    M Nat := do
  let st ← get
  if st.syms.contains name then err s!"'{name}' declared twice"
  let id := st.vars.size
  set { st with vars := st.vars.push { name, width, isState },
                syms := st.syms.insert name (.var id width signed dims) }
  return id

/-- Specialized module name for parameter values. -/
def specName (m : SModule) (ps : List (String × PVal)) : String :=
  if ps.isEmpty then m.name else
  let sanitize (s : String) : String := String.ofList (s.toList.map fun c => if c.isAlphanum then c else '_')
  m.name ++ "__" ++ "_".intercalate (ps.map fun (n, v) => n ++ "_" ++ sanitize v.key)

/-- Elaborate one module with parameter overrides `ovr`; children first.
    Returns the specialized name. -/
partial def elabModule (src : SModule) (ovr : List (String × PVal)) : GM String := do
  -- parameter values: header defaults, overridden
  let hdr := src.params.map (·.1)
  for (n, _) in ovr do
    if !hdr.contains n then throw s!"{src.name}: no parameter '{n}'"
  let run : M Unit := do
    let mut given : List (String × PVal) := []
    for (n, r, dflt) in src.params do
      let v ← match ovr.lookup n with
        | some v => pure v
        | none => cval dflt
      let v ← match r, v with
        | some r, .int x _ s =>
            let w := dimsWidth (← dimsOf [r])
            pure (PVal.int x (some w) s)
        | _, v => pure v
      modify fun st => { st with syms := st.syms.insert n (.param v) }
      if (ovr.lookup n).isSome then given := given ++ [(n, v)]
    -- localparams, in order
    for (l, it) in src.items do
      if let .param n v := it then
        modify fun st => { st with line := l }
        let v ← cval v
        modify fun st => { st with syms := st.syms.insert n (.param v) }
    let mut clockedT : List String := []
    for (_, it) in src.items do
      if let .always _ body := it then clockedT := clockedT ++ stmtTargets body
    -- ports
    for p in src.ports do
      modify fun st => { st with line := p.line }
      if p.dir == .inout then err s!"inout port '{p.name}' (outside the subset)"
      let ds ← dimsOf p.packed
      let ds := if ds.isEmpty then [(0, 0)] else ds
      let id ← addVar p.name (dimsWidth ds) p.signed ds (clockedT.contains p.name)
      modify fun st => if p.dir == .input then { st with inputs := st.inputs.push id }
        else { st with outputs := st.outputs.push id }
    -- declarations
    let mut inits : Array (Nat × String × SExpr) := #[]
    for (l, it) in src.items do
      modify fun st => { st with line := l }
      if let .decl _ signed packed name unpacked init := it then
        let ds ← dimsOf packed
        let ds := if ds.isEmpty then [(0, 0)] else ds
        let us ← dimsOf unpacked
        let isState := clockedT.contains name
        if !us.isEmpty && isState then
          if us.length != 1 then err s!"multi-dimensional memory '{name}'"
          let u := us.head!
          let st ← get
          let id := st.mems.size
          set { st with mems := st.mems.push { name, width := dimsWidth ds, depth := dimLen u },
                        syms := st.syms.insert name (.mem id (dimsWidth ds) ds (min u.1 u.2) (max u.1 u.2)) }
          if init.isSome then err s!"initializer on memory '{name}'"
        else
          let all := us ++ ds
          let id ← addVar name (dimsWidth all) signed all isState
          if let some e := init then
            if isState then
              let v ← cint e
              modify fun st => { st with vars := st.vars.modify id fun d =>
                { d with init := some (v % (2 ^ d.width : Int)).toNat } }
            else inits := inits.push (l, name, e)
    -- continuous items
    for (l, name, e) in inits do
      modify fun st => { st with line := l }
      match e with
      | .pattern es =>
          match ← lookup name with
          | .var x w _ (_ :: rest) =>
              let ew := dimsWidth rest
              let parts ← es.mapM fun p => return (⟨ew, ← elabRhs p ew⟩ : AnyExpr)
              let c := catAll parts
              modify fun st => { st with comb := st.comb.push (.assign (.var x 0 w) (c.to w)) }
          | _ => err s!"assignment pattern for '{name}'"
      | _ =>
          for (lv, a) in ← assigns (.ident name) e do
            modify fun st => { st with comb := st.comb.push (.assign lv a.e) }
    for (l, it) in src.items do
      modify fun st => { st with line := l }
      match it with
      | .assign lhs rhs =>
          for (lv, a) in ← assigns lhs rhs do
            modify fun st => { st with comb := st.comb.push (.assign lv a.e) }
      | .always evs body =>
          let clk := (evs.head?.map (·.2)).getD ""
          if evs.any (·.1 == .negedge) then err "negedge clocking (outside the subset)"
          if evs.length > 1 then
            let note := s!"line {l}: asynchronous reset ({evs.map (·.2)}) taken as synchronous"
            modify fun st => { st with notes := st.notes.push note }
          let b ← elabStmt true body
          modify fun st => { st with seq := st.seq.push ⟨clk, b⟩ }
      | .alwaysComb body =>
          let b ← elabStmt false body
          let ws := b.writes.eraseDups
          for x in ws do
            if ((← get).vars[x]?.map (·.isState)).getD false then
              err "register written by always_comb"
          modify fun st => { st with comb := st.comb.push (.proc ws b) }
      | .inst mname ps iname conns =>
          let some csrc := (← getThe GS).srcs[mname]? | err s!"unknown module '{mname}'"
          let pv ← ps.mapM fun (n, v) => return (n, ← cval v)
          let cname ← (elabModule csrc pv : GM String)
          let some child := (← getThe GS).done[cname]? | err s!"internal: '{cname}' not elaborated"
          let k := (← get).insts.size
          let conn (n : String) : Option (Option SExpr) :=
            (conns.find? (·.formal == n)).map (·.actual)
          for c in conns do
            if !(child.vars.any (·.name == c.formal)) then err s!"'{mname}' has no port '{c.formal}'"
          let mut ins : Array AnyExpr := #[]
          for x in child.inputs do
            let d := child.vars[x]!
            match conn d.name with
            | some (some a) => ins := ins.push ⟨d.width, ← elabRhs a d.width⟩
            | _ => ins := ins.push ⟨d.width, .const 0⟩
          let mut outs : Array (Option LVal) := #[]
          for h : j in [0:child.outputs.size] do
            let d := child.vars[child.outputs[j]]!
            match conn d.name with
            | some (some a) =>
                match ← lvals a with
                | [lv] =>
                    outs := outs.push (some lv)
                    modify fun st => { st with comb := st.comb.push (.instOut k j lv) }
                | _ => err s!"output port '{d.name}' connected to a concatenation"
            | _ => outs := outs.push none
          modify fun st => { st with insts := st.insts.push ⟨iname, cname, ins, outs⟩ }
      | _ => pure ()
    modify fun st => { st with line := src.line }
    let _ := given
  -- the specialized name uses the overridden values as elaborated
  let key := specName src ovr
  if let some _ := (← get).done[key]? then return key
  if (← get).active.contains key then throw s!"recursive instantiation of '{key}'"
  modify fun g => { g with active := key :: g.active }
  let ((), st) ← run.run { mod := key }
  let m0 : Module := { name := key, vars := st.vars, mems := st.mems, inputs := st.inputs,
                       outputs := st.outputs, insts := st.insts, comb := st.comb, seq := st.seq,
                       notes := st.notes }
  let g ← get
  let kidDeps (k j : Nat) : Array Nat :=
    match m0.insts[k]? with
    | some i => match g.done[i.module]? with
      | some c => (c.outDeps[j]?).getD #[]
      | none => #[]
    | none => #[]
  let comb ← match schedule m0 kidDeps with
    | .ok c => pure c
    | .error e => throw e
  let m1 := { m0 with comb }
  let m2 := { m1 with outDeps := outDeps m1 kidDeps }
  modify fun g => { g with done := g.done.insert key m2, order := g.order.push key,
                           active := g.active.erase key }
  return key

/-- Elaborate `tops` (default parameters) and everything they instantiate.
    The design lists children before parents. -/
def elabDesign (srcs : List SModule) (tops : List String) : Except String Design := do
  let g : GS := { srcs := srcs.foldl (fun h m => h.insert m.name m) {} }
  let act : GM Unit := do
    for t in tops do
      match (← get).srcs[t]? with
      | some m => discard <| elabModule m []
      | none => throw s!"no module '{t}'"
  let ((), g) ← act.run g
  return { mods := g.order.map fun n => g.done[n]! }

/-- Parse sources (each `(path, text)`) into modules. -/
def parseSources (files : List (String × String)) : Except String (List SModule) := do
  let mut out := #[]
  for (p, txt) in files do
    match parseFile txt with
    | .ok ms => out := out ++ ms.toArray
    | .error e => throw s!"{p}:{e.line}: {e.msg}"
  return out.toList

end VB.Elab
