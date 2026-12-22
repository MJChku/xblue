-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import XBlue.Emit.Check
import Init.ShareCommon

namespace XBlue.Emit.CachedCheck

open VB

/-- A variable bit set used for invalidating a hoisted wire on later writes. -/
def readMask : List Nat → Nat
  | [] => 0
  | x :: xs => 2^x ||| readMask xs

@[simp] theorem readMask_bit (xs : List Nat) (x : Nat) :
    (readMask xs).testBit x = xs.contains x := by
  induction xs with
  | nil => simp [readMask]
  | cons a xs ih => simp [readMask, Nat.testBit_or, Nat.testBit_two_pow, ih, eq_comm]

structure Saved where
  wire : Wire
  mask : Nat
  valid : mask = readMask wire.c.reads

def save (wire : Wire) : Saved := ⟨wire, readMask wire.c.reads, rfl⟩

def survives (lv : LVal) (entry : Saved) :=
  lv.target.toList.all fun x => !entry.mask.testBit x

theorem filter_saved (lv : LVal) (ws : List Saved) :
    (ws.filter (survives lv)).map Saved.wire =
      (ws.map Saved.wire).filter (fun wr => lv.target.toList.all fun x => !(wr.c.reads.contains x)) := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    simp only [List.filter_cons, List.map_cons, survives, a.valid, readMask_bit]
    split <;> simp_all

private theorem eqSelf {w} (e : VB.Expr w) : eqA e e = true := by
  induction e <;> simp_all [eqA]

/-- Canonicalize the two immutable expression DAGs together before comparing. -/
def equal {w v} (a : VB.Expr w) (b : VB.Expr v) : Bool :=
  if h : v = w then
    let pair := ShareCommon.shareCommon' (a, h ▸ b)
    withPtrEq pair.1 pair.2 (fun _ => eqA pair.1 pair.2)
      (fun eq => eq ▸ eqSelf _)
  else false

theorem equal_eq {w v} (a : VB.Expr w) (b : VB.Expr v) : equal a b = eqA a b := by
  unfold equal
  split
  · rename_i h; subst h; rfl
  · rename_i h
    cases hb : eqA a b with
    | false => rfl
    | true => exact False.elim (h (eqA_sound _ _ hb).1.symm)

def check (n : Nat) : List Saved → List Nat → List CombItem → List CombItem → Option (List Nat)
  | _, fi, [], out => if out.isEmpty then some fi else none
  | W, fi, .assign lv e :: rest, out =>
    match collect n fi (W.map Saved.wire) out with
    | (nws, .assign lv' e' :: out') =>
      let all := W ++ nws.map (fun nw => save nw.wr)
      let wires := all.map Saved.wire
      if equal e (expand wires e') && eqL lv (expandL wires lv') then
        check n (all.filter (survives lv)) (fi ++ nws.map (·.wr.w)) rest out'
      else none
    | _ => none
  | _, _, .proc _ _ :: _, _ => none
  | _, _, .instOut _ _ _ :: _, _ => none

theorem check_eq (n : Nat) (src : List CombItem) (ws : List Saved) (fi : List Nat) (out : List CombItem) :
    check n ws fi src out = checkItems n (ws.map Saved.wire) fi src out := by
  induction src generalizing ws fi out with
  | nil => rfl
  | cons head tail ih =>
    cases head with
    | proc | instOut => rfl
    | assign lv e =>
      simp only [check, checkItems]
      generalize collect n fi (List.map Saved.wire ws) out = coll
      obtain ⟨nws, rest⟩ := coll
      cases rest with
      | nil => rfl
      | cons first more =>
        cases first with
        | proc | instOut => rfl
        | assign lv' e' =>
          simp only [List.map_append, List.map_map, Function.comp_def, save, equal_eq]
          split <;> simp_all [filter_saved, List.map_append, List.map_map, Function.comp_def]

def beginCheck (n : Nat) (ws : List Wire) (fi : List Nat) (src out : List CombItem) :=
  check n (ws.map save) fi src out

@[csimp] theorem checkItems_impl : checkItems = beginCheck := by
  funext n ws fi src out
  simp [beginCheck, check_eq, List.map_map, Function.comp_def, save]

/-- Recompile the existing hoist checker with the certified implementation above. -/
def hoist (m m' : VB.Module) : Bool :=
  hrefsb m &&
  match beginCheck m.vars.size [] [] m.comb.toList m'.comb.toList with
  | none => false
  | some fo =>
    decide (m'.vars.size = m.vars.size + fo.length) &&
    (List.range m.vars.size).all (fun y => decide (m'.vars.getD y default = m.vars.getD y default)) &&
    (List.range fo.length).all (fun j =>
      let d := m'.vars.getD (m.vars.size + j) default
      d.width == fo.getD j 0 && !d.isState && d.init.isNone) &&
    decide (m'.mems = m.mems) && decide (m'.inputs = m.inputs) && decide (m'.outputs = m.outputs) &&
    eqSeq m'.seq.toList m.seq.toList

@[csimp] theorem hoist_impl : hoistCheck = hoist := by
  funext m m'
  unfold hoistCheck hoist
  rw [checkItems_impl]
  cases beginCheck m.vars.size [] [] m.comb.toList m'.comb.toList <;> rfl

end XBlue.Emit.CachedCheck
