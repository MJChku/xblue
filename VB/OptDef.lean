-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import VB.Opt.PPA.PPARewrite
import VB.Sched
import VB.Proof.ExprEq
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Simplifying a lowered module: the passes (definitions)

The lowering produces a straight-line list of `assign x = e` items, one per
wire, in dependency order. These passes make that list smaller and more
readable without changing the module's machine (`VB/Proof/OptSound.lean`
proves each one):

* `rwE`: constant folding, a `mux` with a constant condition, a same-width
  extension, and the replacement of a variable by the definition recorded for
  it (`rwItems` records the definitions it is told to);
* dead-wire elimination (`dceItems`);
* renaming a wire never changes the machine, since `VB` reads no names
  (`Module.renameWires`).

Which definitions are recorded, and which wires are dead or renamed, is
decided by unverified code: the soundness theorems take those decisions as
arguments, and the checks they need run at emit time.
-/

namespace VB

/-! ## Expressions -/

/-- No variable or memory is read. -/
def Expr.closed : {w : Nat} → Expr w → Bool
  | _, .const _ => true
  | _, .var _ _ => false
  | _, .mem _ _ _ => false
  | _, .un _ e => closed e
  | _, .bin _ a b => closed a && closed b
  | _, .cmp _ a b => closed a && closed b
  | _, .red _ e => closed e
  | _, .shift _ e n => closed e && closed n
  | _, .mux c t e => closed c && closed t && closed e
  | _, .concat a b => closed a && closed b
  | _, .repl _ e => closed e
  | _, .zext _ e => closed e
  | _, .sext _ e => closed e
  | _, .extract _ _ e => closed e
  | _, .dynExtract _ e o => closed e && closed o

/-- A closed expression becomes its value. -/
def fold1 {w : Nat} (e : Expr w) : Expr w :=
  if Expr.closed e then .const (e.eval #[] #[]) else e

/-- A `mux` with a constant condition is one of its branches. -/
def mkMux {w : Nat} (c : Expr 1) (t e : Expr w) : Expr w :=
  match c with
  | .const v => if v.getLsbD 0 then t else e
  | _ => fold1 (.mux c t e)

/-- An extension to the operand's own width is the operand. -/
def mkZext {w : Nat} (v : Nat) (e : Expr w) : Expr v :=
  if h : w = v then h ▸ e else fold1 (.zext v e)

/-- `zext w e < c` is true when `c` is at least the range of `e` (the bound check of a
    dynamic index as wide as the array is long). -/
def mkCmp {w : Nat} (op : CmpOp) (a b : Expr w) : Expr 1 :=
  match op, a, b with
  | .ult, .zext (w := n) _ _, .const c => if c.toNat ≥ 2 ^ n then .const 1#1 else fold1 (.cmp op a b)
  | _, _, _ => fold1 (.cmp op a b)

/-- A variable's recorded definition. -/
abbrev Defs := Std.HashMap VarId AnyExpr

/-- Rewrite: variables with a recorded definition (of the variable's width) are
    replaced by it, then each node is simplified. -/
def rwEWith (cfg : PPARewrite.Config) (σ : Defs) : {w : Nat} → Expr w → Expr w
  | _, .const v => .const v
  | w, .var x _ =>
      match σ[x]? with
      | some a => if h : a.w = w then h ▸ a.e else .var x w
      | none => .var x w
  | _, .mem m w a => .mem m w (rwEWith cfg σ a)
  | _, .un op e => fold1 (.un op (rwEWith cfg σ e))
  | _, .bin op a b => PPARewrite.bin cfg.arithmetic fold1 op (rwEWith cfg σ a) (rwEWith cfg σ b)
  | _, .cmp op a b => mkCmp op (rwEWith cfg σ a) (rwEWith cfg σ b)
  | _, .red op e => fold1 (.red op (rwEWith cfg σ e))
  | _, .shift op e n => PPARewrite.shift cfg.lateShift fold1 op (rwEWith cfg σ e) (rwEWith cfg σ n)
  | _, .mux c t e => PPARewrite.mux cfg.muxes mkMux (rwEWith cfg σ c) (rwEWith cfg σ t) (rwEWith cfg σ e)
  | _, .concat a b => fold1 (.concat (rwEWith cfg σ a) (rwEWith cfg σ b))
  | _, .repl n e => fold1 (.repl n (rwEWith cfg σ e))
  | _, .zext v e => mkZext v (rwEWith cfg σ e)
  | _, .sext v e => fold1 (.sext v (rwEWith cfg σ e))
  | _, .extract lo v e => fold1 (.extract lo v (rwEWith cfg σ e))
  | _, .dynExtract v e o => PPARewrite.lane cfg.lanes v fold1 (rwEWith cfg σ e) (rwEWith cfg σ o)

abbrev rwE := rwEWith {}

/-! ## Combinational items -/

/-- The item `x = e` assigning a whole variable. -/
def CombItem.simple (nv : Nat) (width : VarId → Nat) : CombItem → Bool
  | .assign (.var x lo v) (w := w) e =>
      lo == 0 && x < nv && v == w && width x == w && !(e.reads.contains x)
  | _ => false

/-- A structural hash of an expression (collisions are harmless: `cseFind` compares terms). -/
def Expr.hk : {w : Nat} → Expr w → UInt64
  | _, .const v => mixHash 1 (hash v.toNat)
  | _, .var x w => mixHash (mixHash 2 (hash x)) (hash w)
  | _, .mem m _ a => mixHash (mixHash 3 (hash m)) a.hk
  | _, .un _ e => mixHash 4 e.hk
  | _, .bin _ a b => mixHash (mixHash 5 a.hk) b.hk
  | _, .cmp _ a b => mixHash (mixHash 6 a.hk) b.hk
  | _, .red _ e => mixHash 7 e.hk
  | _, .shift _ e n => mixHash (mixHash 8 e.hk) n.hk
  | _, .mux c t e => mixHash (mixHash (mixHash 9 c.hk) t.hk) e.hk
  | _, .concat a b => mixHash (mixHash 10 a.hk) b.hk
  | _, .repl n e => mixHash (mixHash 11 (hash n)) e.hk
  | _, .zext v e => mixHash (mixHash 12 (hash v)) e.hk
  | _, .sext v e => mixHash (mixHash 13 (hash v)) e.hk
  | _, .extract lo v e => mixHash (mixHash (mixHash 14 (hash lo)) (hash v)) e.hk
  | _, .dynExtract v e o => mixHash (mixHash (mixHash 15 (hash v)) e.hk) o.hk

/-- Earlier assignments, by the hash of their right-hand side. -/
abbrev CseTab := Std.HashMap UInt64 (List (VarId × AnyExpr))

/-- A variable already assigned this very expression. -/
def cseFind (cs : CseTab) {w : Nat} (e : Expr w) : Option VarId :=
  match cs[e.hk]? with
  | none => none
  | some l => (l.find? fun p => eqA p.2.e e).map (·.1)

/-- The expression, or the variable that was already assigned it. -/
def cseOr (cs : CseTab) {w : Nat} (e : Expr w) : Expr w :=
  match cseFind cs e with
  | some y => .var y w
  | none => e

/-- Neither a constant nor a variable. -/
def Expr.isAtomE {w : Nat} : Expr w → Bool
  | .const _ => true
  | .var _ _ => true
  | _ => false

/-- Rewrite every item's expression, replacing one equal to an earlier item's by that
    item's variable when `cseOk` (but not a recorded one: it will be replaced by its
    definition);
    `inl x e'` says whether the rewritten definition of `x` is recorded for the items
    after it. -/
def rwItemsWith (cfg : PPARewrite.Config) (inl : VarId → AnyExpr → Bool) (cseOk : VarId → Bool) : Defs → CseTab → List CombItem → List CombItem
  | _, _, [] => []
  | σ, cs, .assign (.var x lo v) (w := w) e :: rest =>
      let e1 := rwEWith cfg σ e
      let e' : Expr w := if cseOk x then cseOr cs e1 else e1
      let rec_ := inl x ⟨w, e'⟩
      let σ' := if rec_ then σ.insert x ⟨w, e'⟩ else σ
      let cs' := if e'.isAtomE || rec_ then cs else cs.insert e'.hk ((x, ⟨w, e'⟩) :: cs.getD e'.hk [])
      .assign (.var x lo v) e' :: rwItemsWith cfg inl cseOk σ' cs' rest
  | σ, cs, it :: rest => it :: rwItemsWith cfg inl cseOk σ cs rest

abbrev rwItems := rwItemsWith {}

/-- The variables an item reads. -/
def CombItem.rd : CombItem → List VarId
  | .assign lv e => lv.reads ++ e.reads
  | .proc _ b => b.reads
  | .instOut _ _ lv => lv.reads

/-- An assignment to a variable `dead` calls dead. -/
def CombItem.deadTgt (dead : VarId → Bool) : CombItem → Bool
  | .assign (.var x _ _) _ => dead x
  | _ => false

/-- Drop the assignments to dead variables. -/
def dceItems (dead : VarId → Bool) (c : List CombItem) : List CombItem :=
  c.filter fun it => !it.deadTgt dead

/-- The variables that stay live: the roots, and what a live assignment reads
    (a backward sweep over the items). -/
def liveVars (roots : List VarId) (c : List CombItem) : Std.HashSet VarId :=
  c.reverse.foldl
    (fun (live : Std.HashSet VarId) it =>
      match it with
      | .assign (.var x _ _) _ =>
          if live.contains x then it.rd.foldl (fun l v => l.insert v) live else live
      | _ => it.rd.foldl (fun l v => l.insert v) (it.writes.foldl (fun l v => l.insert v) live))
    (roots.foldl (fun l v => l.insert v) {})


/-- Rename variables: `f x = some n` renames `x` to `n`. Names are not part of the
    machine. -/
def Module.renameWires (m : Module) (f : VarId → Option String) : Module :=
  { m with vars := m.vars.mapIdx fun i d => { d with name := (f i).getD d.name } }

end VB
