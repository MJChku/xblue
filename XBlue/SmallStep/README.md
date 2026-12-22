# XBlue.SmallStep — small-step semantics over the schedule (issue #62)

`Design.cycle` stays the reference semantics (nothing in `Rule.lean`, `Lower`,
`compile_correct` changed). This layer views one cycle as a sequence of
*leaves* (the `≫` chain flattened; a rule or a whole `∥` group is one leaf)
and proves everything **once, for all designs**. No theorem here, and no
generated proof, unfolds a design's cycle.

## Files

| file | contents |
|---|---|
| `Leaves.lean` | `Sched.leaves`, `Sched.runList`, `Design.leaves/leaf/point`, `point_succ`, **adequacy** `Design.point_end`, `Design.cycle_eq_rest`, `point_add`; relational `Design.Config`, `Design.SmallStep`, `steps_iff`, `steps_end_iff`; invariant rules `point_induction`, `cycle_induction(_at)`, `Design.inv_cycle`, `Design.trace_inv` |
| `Footprint.lean` | read sets `Expr.srcReads`, `Action.reads`, `Sched.reads : Fp` (lists of reg/wire/array positions), `Sched.writesFp`; `SameOn f s t`; `Expr.eval_sameOn`, `Sched.run_pres` (a leaf depends only on its read set); point frames `point_{reg,wire,next}_{mid,start}`, `cycle_{reg,wire,next}_point`, `point_arrs`; `lastWriter`/`firstWriter`, `cycle_*_last`, `cycle_*_none`; `quietIn` + `eval_point_congr` (value of an expression across points); `stableAt` + `eval_point_mix` (read at point `j` = read on cycle-start regs and final wires); writer tables `regFirsts/wireFirsts/wireLasts`, `stableAt_of_tables`, `writesBefore_of_tbl` |
| `Value.lean` | owners of a `∥` tree (`regOwner`, mirrors `State.select`); `regTail/wireTail/arrTail`, `regAct/regExpr`, `wireAct/wireExpr`, `arrAct`; **`cycle_reg_tail`, `cycle_wire_tail`, `cycle_next_tail`**; `regNext/wireNext` + **`cycle_reg_edge`, `cycle_wire_edge`**, `regNext_of_guard`; tables `regTails/wireTails/arrTails` + `*Tail_of_table` |
| `Gen.lean` + `XBlue/SmallStep/gen_smallstep.py` | the per-design generator |
| `Demo/Small.lean` | a small design with an invariant proved through the lemmas |

## API in one screen

```lean
d.leaves : List (Sched S)              d.leaf k : Sched S      -- skip past the end
d.point k inp regs arrs : State S      -- after leaves 0..k-1
point_succ   : d.point (k+1) .. = (d.leaf k).run inp (d.point k ..)      -- no side condition
point_end    : d.point d.leaves.length .. = d.cycle inp regs arrs         -- adequacy
steps_end_iff: ReflTransGen (d.SmallStep inp) ⟨0, d.start regs arrs⟩ ⟨d.leaves.length, s⟩ ↔ s = d.cycle ..

cycle_reg_tail (h : d.regTail m.idx = some j) :
  (d.cycle ..).regs.get m = if (d.regAct j m.idx).fires inp P then (d.regExpr j m).eval (P.read inp)
                            else P.regs.get m                      -- P = d.point j ..
cycle_reg_edge (h : d.regTail m.idx = some j) (hs : d.stableAt j (d.regEdgeReads j m) = true) :
  (d.cycle ..).regs.get m = d.regNext j m inp regs (d.cycle ..).wires arrs
```

Every side condition is a `Bool` over the leaves list (`decide +kernel`
evaluates only the leaves it names), or a lookup in a per-design table proved
once (`regTails_eq : D.regTails = regTailTbl := by decide +kernel`), so each
per-signal lemma costs a `rfl` table lookup.

## How proofs should use it

1. **Next value of a signal**: `rw [X_tail]` (generated) or the generic
   `cycle_reg_tail`/`cycle_wire_tail`. The rule and expression stay named
   (`D.regAct j i`, `D.regExpr j m`); unfold them only through a generated
   literal (`X_expr : D.regExpr j X = <literal> := rfl`).
2. **Edges / pure next-state functions**: use `X_edge : regs' X = D.regNext j X
   inp regs (D.cycle ..).wires arrs`. Prove your pure statement **for an
   abstract `W`** (`D.regNext j X inp regs W arrs = myNext (myIn inp regs W)`,
   by `rw [D.regNext_of_guard .. X_guard, X_expr]; rfl`) and combine with
   `(X_edge ..).trans (h ..)`. Rewriting under `(D.cycle ..).wires` and then
   `rfl` costs 13 s in the kernel on a large design; the abstract-`W` route
   costs 0.1 s.
3. **Facts at a point**: `eval_point_congr` / `eval_point_mix` move a read
   between points or to cycle terms; `point_*_start`, `cycle_*_point` frame a
   single signal. `Sched.run_pres` is the general "depends only on what it
   reads" principle (e.g. for refinement against a second state).
4. **Invariants inside a cycle**: `cycle_induction_at` (state `I k` per leaf),
   then `Design.inv_cycle` / `Design.trace_inv` for all cycles from reset
   (`Demo/Small.lean`).
5. Pitfalls: never unfold
   `D.cycle`/`D.leaves` in the elaborator; `generalize` wires before `rfl`; do
   not unify against `(D.cycle ..).wires` inside a proof (see 2).

## Generator

```
python3 XBlue/SmallStep/gen_smallstep.py --import <design module> --open "<namespaces>" \
  --sig <Sig expr> --design <Design expr> --ns <out namespace> \
  --dir <out dir> --prefix <P> [--edges '*'|a,b] [--literals a,b] [--parts ...]
```
writes `<P>Tables.lean` (tail + first/last-writer tables, checked once),
`<P>Regs.lean`, `<P>Wires.lean` (`X_tail` for every register / wire),
`<P>Arrs.lean` (`memK_tail`, for any `m` with `m.idx = K`), `<P>Edges.lean`
(`X_edge` for every signal whose table check holds; `X_expr`/`X_guard`
literals for `--literals`). Every proof is one line.
