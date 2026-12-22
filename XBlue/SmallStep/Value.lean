-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

/-
  XBlue.SmallStep.Value — the cycle's value of a signal, from its last writer.

  A leaf is a rule or a `∥` tree. `L.regOwner i` is the part of `L` whose
  value `State.select` keeps for register `i` (the right side of a `∥` when it
  writes `i`, else the left), down to a rule. Then, per design `d`:

      d.regTail i   : Option Nat     last writer leaf `j` of `i`, if its owner is a rule
      d.regAct j i  : Action S       that rule
      d.regExpr j m : RExpr S w      its (last) write of `m`

  `cycle_reg_tail` : (d.cycle ..).regs m =
        if (d.regAct j m.idx).fires inp P then (d.regExpr j m).eval (P.read inp) else P.regs m
  with `P = d.point j ..` — one hypothesis `d.regTail m.idx = some j`
  (`decide`, or `regTail_of_table` from a per-design table checked once).
  `cycle_reg_edge` additionally moves every read to the cycle-start
  registers and the cycle's final wires (`State.mix`): the right-hand side is
  `d.regNext j m inp regs (d.cycle ..).wires arrs`, a pure function.
  The same for wires (`wireTail`, `cycle_wire_tail`, `cycle_wire_edge`) and
  arrays (`arrTail`, `cycle_next_tail`).
-/
import XBlue.SmallStep.Footprint
namespace XBlue

variable {S : Sig}

namespace Sched

/-- The rule's action (`{}` for anything else). -/
def act : Sched S → Action S
  | .rule _ a => a
  | _ => {}

def isRule : Sched S → Bool
  | .rule _ _ => true
  | _ => false

theorem eq_rule_of_isRule : ∀ {L : Sched S}, L.isRule = true → ∃ n, L = .rule n L.act
  | .rule n _, _ => ⟨n, rfl⟩
  | .skip, h | .seq _ _, h | .par _ _, h => by simp [isRule] at h

/-- The part of a `∥` tree that owns register `i` (as `State.select` decides). -/
def regOwner : Sched S → Nat → Sched S
  | .par a b, i => if b.regFp i then b.regOwner i else a.regOwner i
  | .skip, _ => .skip
  | .rule n a, _ => .rule n a
  | .seq a b, _ => .seq a b

def wireOwner : Sched S → Nat → Sched S
  | .par a b, i => if b.wireFp i then b.wireOwner i else a.wireOwner i
  | .skip, _ => .skip
  | .rule n a, _ => .rule n a
  | .seq a b, _ => .seq a b

def arrOwner : Sched S → Nat → Sched S
  | .par a b, i => if b.arrFp i then b.arrOwner i else a.arrOwner i
  | .skip, _ => .skip
  | .rule n a, _ => .rule n a
  | .seq a b, _ => .seq a b

variable (inp : Env S.inps) (s : State S)

theorem run_reg_owner {w : Nat} (m : Mem S.regs w) :
    ∀ L : Sched S, (L.run inp s).regs.get m = ((L.regOwner m.idx).run inp s).regs.get m
  | .skip | .rule _ _ | .seq _ _ => rfl
  | .par a b => by
    simp only [run, regOwner, State.select, HList.get_select]
    split
    · exact run_reg_owner m b
    · exact run_reg_owner m a

theorem run_wire_owner {w : Nat} (m : Mem S.wires w) :
    ∀ L : Sched S, (L.run inp s).wires.get m = ((L.wireOwner m.idx).run inp s).wires.get m
  | .skip | .rule _ _ | .seq _ _ => rfl
  | .par a b => by
    simp only [run, wireOwner, State.select, HList.get_select]
    split
    · exact run_wire_owner m b
    · exact run_wire_owner m a

theorem run_next_owner {sh : ArrayShape} (m : Mem S.arrs sh) :
    ∀ L : Sched S, (L.run inp s).next.get m = ((L.arrOwner m.idx).run inp s).next.get m
  | .skip | .rule _ _ | .seq _ _ => rfl
  | .par a b => by
    simp only [run, arrOwner, State.select, HList.get_select]
    split
    · exact run_next_owner m b
    · exact run_next_owner m a

theorem regOwner_fp (i : Nat) : ∀ L : Sched S, L.regFp i = true → (L.regOwner i).regFp i = true
  | .skip, h | .rule _ _, h | .seq _ _, h => h
  | .par a b, h => by
    simp only [regOwner]
    split
    · exact regOwner_fp i b (by assumption)
    · rename_i hb
      simp only [regFp, Bool.or_eq_true] at h
      exact regOwner_fp i a (h.resolve_right hb)

theorem wireOwner_fp (i : Nat) : ∀ L : Sched S, L.wireFp i = true → (L.wireOwner i).wireFp i = true
  | .skip, h | .rule _ _, h | .seq _ _, h => h
  | .par a b, h => by
    simp only [wireOwner]
    split
    · exact wireOwner_fp i b (by assumption)
    · rename_i hb
      simp only [wireFp, Bool.or_eq_true] at h
      exact wireOwner_fp i a (h.resolve_right hb)

theorem arrOwner_fp (i : Nat) : ∀ L : Sched S, L.arrFp i = true → (L.arrOwner i).arrFp i = true
  | .skip, h | .rule _ _, h | .seq _ _, h => h
  | .par a b, h => by
    simp only [arrOwner]
    split
    · exact arrOwner_fp i b (by assumption)
    · rename_i hb
      simp only [arrFp, Bool.or_eq_true] at h
      exact arrOwner_fp i a (h.resolve_right hb)

end Sched

/-! ### A rule that writes a position has a last write of it -/

theorem lastReg_isSome {w : Nat} (m : Mem S.regs w) :
    ∀ ws : List (Write S), (ws.any fun wr => match wr.dst with
      | .reg n => n.idx == m.idx | .wire _ => false) = true → (lastReg m ws).isSome = true
  | [], h => by simp at h
  | wr :: ws, h => by
    simp only [List.any_cons, Bool.or_eq_true] at h
    simp only [lastReg]
    rcases h with h | h
    · cases hl : lastReg m ws with
      | some e => rfl
      | none =>
        simp only [Option.none_or]
        rcases wr with ⟨u, dst, v⟩
        cases dst with
        | wire _ => simp at h
        | reg n =>
          simp only [beq_iff_eq] at h
          simp only [Write.regVal?]
          cases hs : n.same? m with
          | none => exact absurd h (Mem.same?_none n m hs)
          | some _ => rfl
    · obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (lastReg_isSome m ws h)
      simp [he]

theorem lastWire_isSome {w : Nat} (m : Mem S.wires w) :
    ∀ ws : List (Write S), (ws.any fun wr => match wr.dst with
      | .reg _ => false | .wire n => n.idx == m.idx) = true → (lastWire m ws).isSome = true
  | [], h => by simp at h
  | wr :: ws, h => by
    simp only [List.any_cons, Bool.or_eq_true] at h
    simp only [lastWire]
    rcases h with h | h
    · cases hl : lastWire m ws with
      | some e => rfl
      | none =>
        simp only [Option.none_or]
        rcases wr with ⟨u, dst, v⟩
        cases dst with
        | reg _ => simp at h
        | wire n =>
          simp only [beq_iff_eq] at h
          simp only [Write.wireVal?]
          cases hs : n.same? m with
          | none => exact absurd h (Mem.same?_none n m hs)
          | some _ => rfl
    · obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (lastWire_isSome m ws h)
      simp [he]

/-- One rule, one register: the value after the rule. -/
theorem Action.step_reg (a : Action S) (inp : Env S.inps) (s : State S) {w : Nat} (m : Mem S.regs w)
    (e : RExpr S w) (last : lastReg m a.writes = some e) :
    (a.step inp s).regs.get m = if a.fires inp s = true then e.eval (s.read inp) else s.regs.get m := by
  cases f : a.fires inp s
  · rw [Action.step_not_fires f]; rfl
  · exact Action.reg_value a inp s m e last f

theorem Action.step_wire (a : Action S) (inp : Env S.inps) (s : State S) {w : Nat} (m : Mem S.wires w)
    (e : RExpr S w) (last : lastWire m a.writes = some e) :
    (a.step inp s).wires.get m = if a.fires inp s = true then e.eval (s.read inp) else s.wires.get m := by
  cases f : a.fires inp s
  · rw [Action.step_not_fires f]; rfl
  · exact Action.wire_value a inp s m e last f

namespace Design

variable (d : Design S) (inp : Env S.inps) (regs : Env S.regs) (arrs : Arrays S.arrs)

/-- The rule of leaf `j` that owns register `i`. -/
def regAct (j i : Nat) : Action S := ((d.leaf j).regOwner i).act
def wireAct (j i : Nat) : Action S := ((d.leaf j).wireOwner i).act
def arrAct (j i : Nat) : Action S := ((d.leaf j).arrOwner i).act

/-- That rule's (last) write of `m`. -/
def regExpr (j : Nat) {w : Nat} (m : Mem S.regs w) : RExpr S w :=
  (lastReg m (d.regAct j m.idx).writes).getD (.const 0#w)
def wireExpr (j : Nat) {w : Nat} (m : Mem S.wires w) : RExpr S w :=
  (lastWire m (d.wireAct j m.idx).writes).getD (.const 0#w)

/-- The last writer leaf of register `i`, when a single rule there owns `i`. -/
def regTail (i : Nat) : Option Nat :=
  match d.lastWriter Sched.regFp i with
  | some j => if ((d.leaf j).regOwner i).isRule then some j else none
  | none => none

def wireTail (i : Nat) : Option Nat :=
  match d.lastWriter Sched.wireFp i with
  | some j => if ((d.leaf j).wireOwner i).isRule then some j else none
  | none => none

def arrTail (i : Nat) : Option Nat :=
  match d.lastWriter Sched.arrFp i with
  | some j => if ((d.leaf j).arrOwner i).isRule then some j else none
  | none => none

theorem regTail_spec {i j : Nat} (h : d.regTail i = some j) :
    d.lastWriter Sched.regFp i = some j ∧ ((d.leaf j).regOwner i).isRule = true := by
  unfold regTail at h
  split at h
  · rename_i k hk
    split at h
    · injection h with h; subst h; exact ⟨hk, by assumption⟩
    · simp at h
  · simp at h

theorem wireTail_spec {i j : Nat} (h : d.wireTail i = some j) :
    d.lastWriter Sched.wireFp i = some j ∧ ((d.leaf j).wireOwner i).isRule = true := by
  unfold wireTail at h
  split at h
  · rename_i k hk
    split at h
    · injection h with h; subst h; exact ⟨hk, by assumption⟩
    · simp at h
  · simp at h

theorem arrTail_spec {i j : Nat} (h : d.arrTail i = some j) :
    d.lastWriter Sched.arrFp i = some j ∧ ((d.leaf j).arrOwner i).isRule = true := by
  unfold arrTail at h
  split at h
  · rename_i k hk
    split at h
    · injection h with h; subst h; exact ⟨hk, by assumption⟩
    · simp at h
  · simp at h

/-- **Next value of a register from its last writer.** -/
theorem cycle_reg_tail {j : Nat} {w : Nat} (m : Mem S.regs w) (h : d.regTail m.idx = some j) :
    (d.cycle inp regs arrs).regs.get m =
      if (d.regAct j m.idx).fires inp (d.point j inp regs arrs) = true then
        (d.regExpr j m).eval ((d.point j inp regs arrs).read inp)
      else (d.point j inp regs arrs).regs.get m := by
  obtain ⟨hl, hr⟩ := d.regTail_spec h
  have hfp := Sched.regOwner_fp m.idx _ (d.lastWriter_some hl).2.1
  rw [cycle_reg_last d inp regs arrs m hl, Sched.run_reg_owner]
  unfold regExpr regAct
  generalize (d.leaf j).regOwner m.idx = L at hr hfp ⊢
  cases L with
  | rule n a =>
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (lastReg_isSome m _ hfp)
    simp only [Sched.act, he, Option.getD_some]
    exact Action.step_reg _ inp _ m e he
  | skip => simp [Sched.isRule] at hr
  | seq _ _ => simp [Sched.isRule] at hr
  | par _ _ => simp [Sched.isRule] at hr

theorem cycle_wire_tail {j : Nat} {w : Nat} (m : Mem S.wires w) (h : d.wireTail m.idx = some j) :
    (d.cycle inp regs arrs).wires.get m =
      if (d.wireAct j m.idx).fires inp (d.point j inp regs arrs) = true then
        (d.wireExpr j m).eval ((d.point j inp regs arrs).read inp)
      else (d.point j inp regs arrs).wires.get m := by
  obtain ⟨hl, hr⟩ := d.wireTail_spec h
  have hfp := Sched.wireOwner_fp m.idx _ (d.lastWriter_some hl).2.1
  rw [cycle_wire_last d inp regs arrs m hl, Sched.run_wire_owner]
  unfold wireExpr wireAct
  generalize (d.leaf j).wireOwner m.idx = L at hr hfp ⊢
  cases L with
  | rule n a =>
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (lastWire_isSome m _ hfp)
    simp only [Sched.act, he, Option.getD_some]
    exact Action.step_wire _ inp _ m e he
  | skip => simp [Sched.isRule] at hr
  | seq _ _ => simp [Sched.isRule] at hr
  | par _ _ => simp [Sched.isRule] at hr

/-- **The array after the cycle**, from its last writer rule's ports. -/
theorem cycle_next_tail {j : Nat} {sh : ArrayShape} (m : Mem S.arrs sh) (h : d.arrTail m.idx = some j) :
    (d.cycle inp regs arrs).next.get m =
      (arrayWritesIf ((d.arrAct j m.idx).fires inp (d.point j inp regs arrs)) (d.point j inp regs arrs) inp
        (d.arrAct j m.idx).arrayWrites (d.point j inp regs arrs)).next.get m := by
  obtain ⟨hl, hr⟩ := d.arrTail_spec h
  rw [cycle_next_last d inp regs arrs m hl, Sched.run_next_owner]
  unfold arrAct
  generalize (d.leaf j).arrOwner m.idx = L at hr ⊢
  cases L with
  | rule n a => rw [Sched.run, Action.step_next]; rfl
  | skip => simp [Sched.isRule] at hr
  | seq _ _ => simp [Sched.isRule] at hr
  | par _ _ => simp [Sched.isRule] at hr

/-! ### Edges: the whole right-hand side over cycle-start registers and final wires -/

/-- What the register edge reads: the guard, the write, and the register itself. -/
def regEdgeReads (j : Nat) {w : Nat} (m : Mem S.regs w) : Fp :=
  (d.regAct j m.idx).guard.srcReads ++ (d.regExpr j m).srcReads ++ ⟨[m.idx], [], []⟩

def wireEdgeReads (j : Nat) {w : Nat} (m : Mem S.wires w) : Fp :=
  (d.wireAct j m.idx).guard.srcReads ++ (d.wireExpr j m).srcReads

/-- The next value of register `m` (last writer `j`) as a function of the
    inputs, the cycle-start registers and arrays, and the final wires `W`. -/
def regNext (j : Nat) {w : Nat} (m : Mem S.regs w) (inp : Env S.inps) (regs : Env S.regs)
    (W : Env S.wires) (arrs : Arrays S.arrs) : BitVec w :=
  if (d.regAct j m.idx).guard.eval ((State.mix regs W arrs).read inp) = 1#1 then
    (d.regExpr j m).eval ((State.mix regs W arrs).read inp)
  else regs.get m

/-- The value of wire `m` (last writer `j`, no earlier writer) in the same terms. -/
def wireNext (j : Nat) {w : Nat} (m : Mem S.wires w) (inp : Env S.inps) (regs : Env S.regs)
    (W : Env S.wires) (arrs : Arrays S.arrs) : BitVec w :=
  if (d.wireAct j m.idx).guard.eval ((State.mix regs W arrs).read inp) = 1#1 then
    (d.wireExpr j m).eval ((State.mix regs W arrs).read inp)
  else d.wireInit.get m

/-- **Register edge**: `regs' m = d.regNext j m inp regs W arrs` with `W` the
    cycle's final wires. Prove facts about `regNext` for an abstract `W`, then
    instantiate (never unify against `(d.cycle ..).wires` inside a proof). -/
theorem cycle_reg_edge {j : Nat} {w : Nat} (m : Mem S.regs w) (h : d.regTail m.idx = some j)
    (hs : d.stableAt j (d.regEdgeReads j m) = true) :
    (d.cycle inp regs arrs).regs.get m = d.regNext j m inp regs (d.cycle inp regs arrs).wires arrs := by
  have ag := d.sameOn_point_mix inp regs arrs j _ hs
  rw [cycle_reg_tail d inp regs arrs m h, Action.fires,
    Expr.eval_sameOn inp _ ag.left.left, Expr.eval_sameOn inp _ ag.left.right,
    ag.regs m (by simp [regEdgeReads])]
  simp only [decide_eq_true_eq]; rfl

/-- **Wire edge**, for a wire no leaf before its last writer writes. -/
theorem cycle_wire_edge {j : Nat} {w : Nat} (m : Mem S.wires w) (h : d.wireTail m.idx = some j)
    (hs : d.stableAt j (d.wireEdgeReads j m) = true)
    (hb : d.writesBefore Sched.wireFp j m.idx = false) :
    (d.cycle inp regs arrs).wires.get m = d.wireNext j m inp regs (d.cycle inp regs arrs).wires arrs := by
  have ag := d.sameOn_point_mix inp regs arrs j _ hs
  rw [cycle_wire_tail d inp regs arrs m h, Action.fires,
    Expr.eval_sameOn inp _ ag.left, Expr.eval_sameOn inp _ ag.right,
    point_wire_start d inp regs arrs j m hb]
  simp only [decide_eq_true_eq]; rfl

/-- An unguarded writer: the next value is the write itself. -/
theorem regNext_of_guard {j : Nat} {w : Nat} (m : Mem S.regs w) (W : Env S.wires)
    (hg : (d.regAct j m.idx).guard = .const 1#1) :
    d.regNext j m inp regs W arrs = (d.regExpr j m).eval ((State.mix regs W arrs).read inp) := by
  simp only [regNext, hg]; rfl

theorem wireNext_of_guard {j : Nat} {w : Nat} (m : Mem S.wires w) (W : Env S.wires)
    (hg : (d.wireAct j m.idx).guard = .const 1#1) :
    d.wireNext j m inp regs W arrs = (d.wireExpr j m).eval ((State.mix regs W arrs).read inp) := by
  simp only [wireNext, hg]; rfl

/-! ### Per-design tables, checked once -/

/-- `regTail` of every register position. -/
def regTails : List (Option Nat) := (List.range S.regs.length).map d.regTail
def wireTails : List (Option Nat) := (List.range S.wires.length).map d.wireTail
def arrTails : List (Option Nat) := (List.range S.arrs.length).map d.arrTail

theorem tail_of_table {f : Nat → Option Nat} {n : Nat} {tbl : List (Option Nat)}
    (ht : (List.range n).map f = tbl) {i j : Nat} (hj : tbl[i]? = some (some j)) : f i = some j := by
  subst ht
  by_cases hi : i < n
  · simpa [List.getElem?_map, List.getElem?_range hi] using hj
  · rw [List.getElem?_map, List.getElem?_eq_none (by simp; omega)] at hj
    simp at hj

theorem regTail_of_table {tbl : List (Option Nat)} (ht : d.regTails = tbl) {w : Nat} (m : Mem S.regs w)
    {j : Nat} (hj : tbl[m.idx]? = some (some j)) : d.regTail m.idx = some j :=
  tail_of_table ht hj

theorem wireTail_of_table {tbl : List (Option Nat)} (ht : d.wireTails = tbl) {w : Nat} (m : Mem S.wires w)
    {j : Nat} (hj : tbl[m.idx]? = some (some j)) : d.wireTail m.idx = some j :=
  tail_of_table ht hj

theorem arrTail_of_table {tbl : List (Option Nat)} (ht : d.arrTails = tbl) {sh : ArrayShape}
    (m : Mem S.arrs sh) {j : Nat} (hj : tbl[m.idx]? = some (some j)) : d.arrTail m.idx = some j :=
  tail_of_table ht hj

end Design

end XBlue
