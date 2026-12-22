-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

/-
  XBlue.SmallStep.Gen — text of the per-design small-step lemmas.

  Driven by `tools/gen_smallstep.py`, which `#eval`s these functions on a
  concrete design and writes the result as Lean files. Every emitted proof is
  one line on top of the generic theorems of `XBlue.SmallStep.Value`:

    * tables:  `regTailTbl`, `wireTailTbl`, `arrTailTbl` (literals) and
               `regTails_eq : D.regTails = regTailTbl` (one `decide +kernel`
               for the whole design);
    * `X_tail`: the register / wire `X` after the cycle, from its last writer
               (`cycle_reg_tail` / `cycle_wire_tail`, table lookup by `rfl`);
    * `memK_tail`: array `K` (for any `m` with `m.idx = K`);
    * `X_edge`: the same over cycle-start registers and final wires
               (`cycle_reg_edge` / `cycle_wire_edge`, one `decide +kernel`);
    * `X_expr`: the last writer's expression as a literal (`rfl`).
-/
import XBlue.SmallStep.Value
namespace XBlue.SmallStep.Gen

variable {S : Sig}

def names {ι : Type} : {ws : List ι} → HList (fun _ => String) ws → List String
  | [], .nil => []
  | _ :: _, .cons x xs => x :: names xs

def srcTerm (d : Design S) : {w : Nat} → Src S w → String
  | _, .reg m => s!"(Src.reg {(names d.regNames).getD m.idx "?"})"
  | _, .wire m => s!"(Src.wire {(names d.wireNames).getD m.idx "?"})"
  | _, .inp m => s!"(Src.inp {(names d.inpNames).getD m.idx "?"})"
  | _, .arr _ => "ARRAY"

/-- An `RExpr` as a Lean term, so that `e = term` is proved by `rfl`. -/
def exprTerm (d : Design S) : {w : Nat} → Expr (Src S) w → String
  | w, .const v => s!"(Expr.const (w := {w}) {v.toNat}#{w})"
  | _, .var v => s!"(Expr.var {srcTerm d v})"
  | _, .binop op a b => s!"(Expr.binop {repr op} {exprTerm d a} {exprTerm d b})"
  | _, .cmp op a b => s!"(Expr.cmp {repr op} {exprTerm d a} {exprTerm d b})"
  | _, .mulWide a b => s!"(Expr.mulWide {exprTerm d a} {exprTerm d b})"
  | _, .notOp a => s!"(Expr.notOp {exprTerm d a})"
  | _, .slice e hi lo => s!"(Expr.slice {exprTerm d e} {hi} {lo})"
  | _, .concat a b => s!"(Expr.concat {exprTerm d a} {exprTerm d b})"
  | _, .mux c t e => s!"(Expr.mux {exprTerm d c} {exprTerm d t} {exprTerm d e})"
  | _, .repeat_ n e => s!"(Expr.repeat_ {n} {exprTerm d e})"
  | _, .sext e t _ => s!"(Expr.sext {exprTerm d e} {t} (by decide))"
  | _, .zext e t _ => s!"(Expr.zext {exprTerm d e} {t} (by decide))"
  | _, .dynSlice a i s => s!"(Expr.dynSlice {exprTerm d a} {exprTerm d i} {s})"
  | _, .dynUpdate a i v => s!"(Expr.dynUpdate {exprTerm d a} {exprTerm d i} {exprTerm d v})"
  | _, .aread _ _ => "ARRAY"

def optTerm : Option Nat → String
  | some j => s!"some {j}"
  | none => "none"

def tblTerm (l : List (Option Nat)) : String :=
  "[" ++ ", ".intercalate (l.map optTerm) ++ "]"

/-- Table definitions and their one-shot checks. -/
def tables (d : Design S) (D : String) : String :=
  s!"def regTailTbl : List (Option Nat) := {tblTerm d.regTails}\n" ++
  s!"def wireTailTbl : List (Option Nat) := {tblTerm d.wireTails}\n" ++
  s!"def arrTailTbl : List (Option Nat) := {tblTerm d.arrTails}\n\n" ++
  s!"theorem regTails_eq : {D}.regTails = regTailTbl := by decide +kernel\n" ++
  s!"theorem wireTails_eq : {D}.wireTails = wireTailTbl := by decide +kernel\n" ++
  s!"theorem arrTails_eq : {D}.arrTails = arrTailTbl := by decide +kernel\n\n" ++
  s!"def regFirstTbl : List (Option Nat) := {tblTerm d.regFirsts}\n" ++
  s!"def wireFirstTbl : List (Option Nat) := {tblTerm d.wireFirsts}\n" ++
  s!"def wireLastTbl : List (Option Nat) := {tblTerm d.wireLasts}\n\n" ++
  s!"theorem regFirsts_eq : {D}.regFirsts = regFirstTbl := by decide +kernel\n" ++
  s!"theorem wireFirsts_eq : {D}.wireFirsts = wireFirstTbl := by decide +kernel\n" ++
  s!"theorem wireLasts_eq : {D}.wireLasts = wireLastTbl := by decide +kernel\n"

def args (Sg : String) : String :=
  s!"(inp : Env {Sg}.inps) (regs : Env {Sg}.regs) (arrs : Arrays {Sg}.arrs)"

def regTail (D Sg X : String) (j : Nat) : String :=
  let P := s!"({D}.point {j} inp regs arrs)"
  s!"theorem {X}_tail {args Sg} :\n" ++
  s!"    ({D}.cycle inp regs arrs).regs.get {X} =\n" ++
  s!"      if ({D}.regAct {j} {X}.idx).fires inp {P} = true then ({D}.regExpr {j} {X}).eval ({P}.read inp)\n" ++
  s!"      else {P}.regs.get {X} :=\n" ++
  s!"  {D}.cycle_reg_tail inp regs arrs {X} ({D}.regTail_of_table regTails_eq {X} rfl)\n"

def wireTail (D Sg X : String) (j : Nat) : String :=
  let P := s!"({D}.point {j} inp regs arrs)"
  s!"theorem {X}_tail {args Sg} :\n" ++
  s!"    ({D}.cycle inp regs arrs).wires.get {X} =\n" ++
  s!"      if ({D}.wireAct {j} {X}.idx).fires inp {P} = true then ({D}.wireExpr {j} {X}).eval ({P}.read inp)\n" ++
  s!"      else {P}.wires.get {X} :=\n" ++
  s!"  {D}.cycle_wire_tail inp regs arrs {X} ({D}.wireTail_of_table wireTails_eq {X} rfl)\n"

def arrTail (D Sg : String) (k j : Nat) : String :=
  let P := s!"({D}.point {j} inp regs arrs)"
  s!"theorem mem{k}_tail {args Sg} \{sh : ArrayShape} (m : Mem {Sg}.arrs sh) (hm : m.idx = {k}) :\n" ++
  s!"    ({D}.cycle inp regs arrs).next.get m =\n" ++
  s!"      (arrayWritesIf (({D}.arrAct {j} m.idx).fires inp {P}) {P} inp ({D}.arrAct {j} m.idx).arrayWrites {P}).next.get m :=\n" ++
  s!"  {D}.cycle_next_tail inp regs arrs m ({D}.arrTail_of_table arrTails_eq m (by rw [hm]; rfl))\n"

def regEdge (D Sg X : String) (j : Nat) : String :=
  s!"theorem {X}_edge {args Sg} :\n" ++
  s!"    ({D}.cycle inp regs arrs).regs.get {X} = {D}.regNext {j} {X} inp regs ({D}.cycle inp regs arrs).wires arrs :=\n" ++
  s!"  {D}.cycle_reg_edge inp regs arrs {X} ({D}.regTail_of_table regTails_eq {X} rfl)\n" ++
  s!"    ({D}.stableAt_of_tables regFirsts_eq wireLasts_eq (by decide +kernel))\n"

def wireEdge (D Sg X : String) (j : Nat) : String :=
  s!"theorem {X}_edge {args Sg} :\n" ++
  s!"    ({D}.cycle inp regs arrs).wires.get {X} = {D}.wireNext {j} {X} inp regs ({D}.cycle inp regs arrs).wires arrs :=\n" ++
  s!"  {D}.cycle_wire_edge inp regs arrs {X} ({D}.wireTail_of_table wireTails_eq {X} rfl)\n" ++
  s!"    ({D}.stableAt_of_tables regFirsts_eq wireLasts_eq (by decide +kernel))\n" ++
  s!"    ({D}.writesBefore_of_tbl wireFirsts_eq (by decide +kernel))\n"

/-- `X_expr` (and `X_guard` when the guard is not constant) as literals. -/
def regExprLemma (d : Design S) (D X : String) (j : Nat) {w : Nat} (m : Mem S.regs w) : String :=
  let e := exprTerm d (d.regExpr j m)
  let g := (d.regAct j m.idx).guard
  let gs := exprTerm d g
  if ((e ++ gs).splitOn "ARRAY").length > 1 then s!"-- {X}: reads an array, no literal emitted\n" else
  s!"theorem {X}_expr : {D}.regExpr {j} {X} =\n  {e} := rfl\n" ++
  s!"theorem {X}_guard : ({D}.regAct {j} {X}.idx).guard =\n  {gs} := rfl\n"

def wireExprLemma (d : Design S) (D X : String) (j : Nat) {w : Nat} (m : Mem S.wires w) : String :=
  let e := exprTerm d (d.wireExpr j m)
  let g := (d.wireAct j m.idx).guard
  let gs := exprTerm d g
  if ((e ++ gs).splitOn "ARRAY").length > 1 then s!"-- {X}: reads an array, no literal emitted\n" else
  s!"theorem {X}_expr : {D}.wireExpr {j} {X} =\n  {e} := rfl\n" ++
  s!"theorem {X}_guard : ({D}.wireAct {j} {X}.idx).guard =\n  {gs} := rfl\n"

def sigmas {ι : Type} {f : ι → Type} : {vs : List ι} → HList f vs → List (Σ w, f w)
  | [], .nil => []
  | _ :: _, .cons x xs => ⟨_, x⟩ :: sigmas xs

/-- `X_tail` for every register and wire, `memK_tail` for every array. -/
def tailsPart (d : Design S) (D Sg : String) (kind : String) : String :=
  match kind with
  | "regs" => String.join <| (sigmas (HList.mems S.regs)).map fun ⟨_, m⟩ =>
      let X := (names d.regNames).getD m.idx "?"
      match d.regTail m.idx with
      | some j => regTail D Sg X j ++ "\n"
      | none => s!"-- {X}: no single-rule last writer\n"
  | "wires" => String.join <| (sigmas (HList.mems S.wires)).map fun ⟨_, m⟩ =>
      let X := (names d.wireNames).getD m.idx "?"
      match d.wireTail m.idx with
      | some j => wireTail D Sg X j ++ "\n"
      | none => s!"-- {X}: no single-rule last writer\n"
  | _ => String.join <| (sigmas (HList.mems S.arrs)).map fun ⟨_, m⟩ =>
      match d.arrTail m.idx with
      | some j => arrTail D Sg m.idx j ++ "\n"
      | none => s!"-- array {m.idx}: no single-rule last writer\n"

/-- Does the edge lemma's table check hold (evaluated at generation time)? -/
def regEdgeOK (d : Design S) (rf wl : List (Option Nat)) (j : Nat) {w : Nat} (m : Mem S.regs w) : Bool :=
  Design.stableTbl j (d.regEdgeReads j m) rf wl

def wireEdgeOK (d : Design S) (rf wl wf : List (Option Nat)) (j : Nat) {w : Nat} (m : Mem S.wires w) : Bool :=
  Design.stableTbl j (d.wireEdgeReads j m) rf wl &&
    (match wf[m.idx]? with | some none => true | some (some k) => decide (j ≤ k) | none => false)

/-- `X_edge` for the named signals (`["*"]`: every register and wire whose
    edge check holds), plus the literals `X_expr`, `X_guard` for `lits`. -/
def edgesPart (d : Design S) (D Sg : String) (xs lits : List String) : String :=
  let regs := sigmas (HList.mems S.regs)
  let wires := sigmas (HList.mems S.wires)
  let all := xs == ["*"]
  let rf := d.regFirsts
  let wl := d.wireLasts
  let wf := d.wireFirsts
  let rn := names d.regNames
  let wn := names d.wireNames
  let regPart := String.join <| regs.map fun ⟨_, m⟩ =>
    let X := rn.getD m.idx "?"
    if !(all || xs.contains X || lits.contains X) then "" else
    match d.regTail m.idx with
    | some j =>
      if !regEdgeOK d rf wl j m then s!"-- {X}: edge check fails (reads a register written before leaf {j} or a wire written after)\n" else
      (if lits.contains X then regExprLemma d D X j m else "") ++ regEdge D Sg X j ++ "\n"
    | none => s!"-- {X}: no single-rule last writer\n"
  let wirePart := String.join <| wires.map fun ⟨_, m⟩ =>
    let X := wn.getD m.idx "?"
    if !(all || xs.contains X || lits.contains X) then "" else
    match d.wireTail m.idx with
    | some j =>
      if !wireEdgeOK d rf wl wf j m then s!"-- {X}: edge check fails (written before leaf {j}, or reads a register written before / a wire written after)\n" else
      (if lits.contains X then wireExprLemma d D X j m else "") ++ wireEdge D Sg X j ++ "\n"
    | none => s!"-- {X}: no single-rule last writer\n"
  regPart ++ wirePart

end XBlue.SmallStep.Gen
