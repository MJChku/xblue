-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import VB.Proof.OptSound

/-!
# The simplification pipeline

`Module.optimize m limit keep names` runs, on a lowered module,

1. `optSubst` with the constants and copies (`x = c`, `x = y`) recorded: they
   are folded into their readers; an item whose right-hand side repeats an earlier
   one's (and which `cseOk`) becomes a copy of it;
2. `optDce`: the wires nothing live reads are dropped;
3. `optSubst` with the wires read exactly once, by one combinational item, and
   of at most `limit` nodes (or copied by an output), and not `keep`, recorded: they are
   inlined into the reader, as are cheap ones (`isCheap`) wherever they are read;
4. `optDce` again;
5. `renameWires` by `names`.

`optimize_equiv`: the result is equivalent to the input, whatever `limit`, `keep` and
`names` are.
-/

namespace VB

/-- How often each variable is read by a combinational item. -/
def Module.useCounts (m : Module) : Std.HashMap VarId Nat :=
  m.comb.foldl (fun h it => it.rd.foldl (fun h v => h.insert v (h.getD v 0 + 1)) h) {}

/-- The variables that something observable depends on (outputs, registers, clocked blocks,
    and what a live assignment reads). -/
def Module.liveSet (m : Module) : Std.HashSet VarId :=
  let roots := m.outputs.toList ++ (List.range m.vars.size).filter (fun i => (m.vars[i]!).isState) ++
    m.seq.toList.flatMap (fun b => b.body.reads ++ b.body.writes)
  liveVars roots m.comb.toList

/-- A constant or a variable. -/
def AnyExpr.isAtom (a : AnyExpr) : Bool :=
  match a.e with
  | .const _ => true
  | .var _ _ => true
  | _ => false

/-- A selection, a comparison with a constant or the like: cheaper to repeat than to name. -/
def AnyExpr.isCheap (a : AnyExpr) (limit : Nat) : Bool :=
  match a.e with
  | .mem .. => false
  | e => decide (e.size ≤ limit)

/-- The wires an output is a plain copy of. -/
def Module.outCopies (m : Module) : Std.HashSet VarId :=
  m.comb.foldl (fun s it =>
    match it with
    | .assign (.var y _ _) (.var x _) => if m.outputs.contains y then s.insert x else s
    | _ => s) {}

/-- What `inlineOnce` decides by (computed once, not at every question). -/
structure InlinePolicy where
  limit : Nat
  cheap : Nat
  uses : Std.HashMap VarId Nat
  seqReads : Std.HashSet VarId
  outCopies : Std.HashSet VarId

def Module.inlinePolicy (m : Module) (limit cheap : Nat) : InlinePolicy where
  limit := limit
  cheap := cheap
  uses := m.useCounts
  seqReads := m.seq.toList.foldl (fun s b => (b.body.reads ++ b.body.writes).foldl (·.insert ·) s) {}
  outCopies := m.outCopies

/-- Wires, not `keep` and not read by a clocked block, that are read once and small, or
    are what an output copies, or are cheap (`isCheap`). -/
def InlinePolicy.inl (p : InlinePolicy) (keep : VarId → Bool) (x : VarId) (a : AnyExpr) : Bool :=
  !keep x && !(p.seqReads.contains x) &&
    ((p.uses.getD x 0 == 1 && (p.outCopies.contains x || decide (a.e.size ≤ p.limit))) || a.isCheap p.cheap)

def Module.optimize (m : Module) (limit cheap : Nat) (keep cseOk : VarId → Bool)
    (names : Module → Std.HashMap VarId String)
    (cfg : PPARewrite.Config := {}) : Module :=
  let m1 := m.optSubst (fun _ a => a.isAtom) cseOk cfg
  let live1 := m1.liveSet
  let m2 := m1.optDce (fun x => !live1.contains x)
  let pol := m2.inlinePolicy limit cheap
  let m3 := m2.optSubst (fun x a => pol.inl keep x a || (cfg.lateShift && LateShift.eligible a)) cseOk cfg
  let live3 := m3.liveSet
  let m4 := m3.optDce (fun x => !live3.contains x)
  let nm := names m4
  m4.renameWires (fun x => nm[x]?)

theorem optimize_equiv (m : Module) (limit cheap : Nat) (keep cseOk : VarId → Bool) (names : Module → Std.HashMap VarId String)
    (cfg : PPARewrite.Config := {}) :
    Mealy.Equiv (m.optimize limit cheap keep cseOk names cfg).flatDen m.flatDen := by
  unfold Module.optimize
  exact (renameWires_equiv _ _).trans <| (optDce_equiv _ _).trans <|
    (optSubst_equiv _ _ _ cfg).trans <| (optDce_equiv _ _).trans (optSubst_equiv _ _ _ cfg)

end VB
