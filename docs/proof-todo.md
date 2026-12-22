# XBlue: theorems stated but not yet proved

XBlue lowers rule designs to `VB` (the SystemVerilog embedding in `VB/`). The
definitions are in the build; the theorems below are **not** (no `sorry` is
committed). Each package is a self-contained task: put it
in the named file, import what it says, build with
`timeout 600 lake build <Module>`. No `sorry`, `axiom` or `native_decide`;
`bv_decide`, `decide +kernel` and `omega` are fine. Definitions may be
added; the **final statement of each package must be kept exactly** (a
hypothesis may only be dropped, never added).

`VB/PLAN.md` holds the packages about `VB` itself. Proved in `VB/Proof/`:
P1–P6, P7a (renaming), P8, P9. **Pending: P7b–P7d** (flattening soundness:
`seqNext` splitting, comb reordering, assembly into `flatten_sound`), in
progress; until then `vb flatcheck` tests flattening by simulation.

## Already proved (in the build)

| Theorem | File |
|---|---|
| `Expr.eval_toVB`: the `VB` translation of a rule expression means the same | `XBlue/Core/Expr.lean` |
| `BinOp.eval_toVB`, `CmpOp.eval_toVB`: XBlue operators = `VB` operators | `XBlue/Core/Expr.lean` |
| `compile_correct`: the `Block` compiler = `Sched.run` | `XBlue/Lower/Netlist.lean` |
| `Memory.writeVal_eq_word`, `readVal_eq_word`, `maskedLaneWriteVal_zero` | `XBlue/Core/Memory.lean` |
| `Prune.outputs_equal`: pruning keeps the outputs | `XBlue/Prune.lean` |
| P1: `Prune.lower_run_outs` (lowered pruned design has the original outputs, `rst` low; with `machine_outs_eq`) | `XBlue/Prune/Lower.lean` |
| Shell: `Emit.shell_equiv` (`ShellShape C T`: the wiring-only shell's hierarchical semantics is the core's machine with inputs mapped by `shellIn T`), `Emit.shellShapeb_sound`, `Emit.design_den_shell`, **`Emit.emittedTop_correct`** (supported schedule ∧ `hoistCheck` ∧ `shellShapeb` → the emitted top `Design.den ⟨#[core, shell]⟩ 1 shell` ≡ `ruleMachine d` through `shellIn shell`) | `XBlue/Emit/Shell.lean`, `XBlue/Emit/Shapes.lean` |
| E1 (translation validation): `Emit.hoistCheck` (computable), `hoistCheck_sound : hoistCheck m m' = true → HoistRel m m'`, `eqA_sound`/`checkItems_sound`; `Emit.lowerShared_correct`: if `hoistCheck (lowerFast d n) (lowerShared d n)` passes, the emitted core ≡ the rule design | `XBlue/Emit/Check.lean`, `XBlue/Emit/Valid.lean` |
| E1: `Emit.hoistSpec_equiv` (via `hoistRel_equiv`: any `HoistRel m m'`, i.e. `m'` = `m` with shared-subexpression wires, is equivalent to `m`; `hoistSpec` picks such an `m'`), `Emit.lowerShared_spec_correct` | `XBlue/Emit/Correct.lean` |
| L5: `Lower.lowerFast_eq` (`lowerFast d n = lower d n`; the two printed `Body`s are equal, by a simulation `Sim`/`sched_sim` of `Fast.sched` against `compileSched`) | `XBlue/Lower/FastEq.lean` |
| L4: `Lower.lower_correct` (the lowering is equivalent to the rule design, under `Sched.supported`; assembled from `cycle_spec`, `step_spec`, `state_to_rule`, `rule_to_state`) | `XBlue/Lower/Correct.lean`, `XBlue/Lower/Init.lean`, `XBlue/Lower/Fold.lean`, `XBlue/Lower/Layout.lean` |
| L3: `Lower.portStmt_exec` (a write port is `maskedLaneWriteVal` on the packed array; stronger `portStmt_exec'` with frame; the unused `{S}` binder dropped) | `XBlue/Lower/Ports.lean` |
| L2: `Lower.blockBody_binds` (the binds compute the block's signals; adjusted statement: signal classes `Cls`, `BlockGood`), `Lower.compile_good` (the compiled block of a supported schedule reads scalars as variables and arrays as memories), `Expr.eval_toVB'` | `XBlue/Lower/Binds.lean` |

Test, not proof: `XBlue.LowerCheck.agree d m n` simulates the rule design
against a lowered module (`lower`, `lowerFast` or the emitted
`Emit.lowerShared`) on random inputs; `lowerFast d = lower d` is now proved
(`lowerFast_eq`), so by `lower_correct` the direct lowering is correct too.

## Lowering correctness (packages L2–L5)

**L2, L3, L4 and L5 are proved** (see the table above).
`lower_correct` is stated in `XBlue/Lower/Correct.lean` exactly as

```lean
theorem lower_correct {S : Sig} (d : Design S) (moduleName : String)
    (h : Sched.supported d.sched = true) :
    VB.Mealy.Equiv (lower d moduleName).flatDen (ruleMachine d)
```

The bisimulation is `StateRel d moduleName`; `Lower.step_spec` is the
bisimulation step (outputs and next state of one cycle), `Lower.cycle_spec`
analyses the combinational part of a cycle (wire defaults, binds through
`blockBody_binds`, outputs), `Lower.state_to_rule`/`rule_to_state` relate the
initial states. L2 was adjusted as allowed: the binds lemma needs the signal
classes (`Cls`, `BlockGood`: scalar signals live in variables, array signals
in memories) and `compile_good` shows the compiled block of a supported
schedule satisfies them.

## Emission (package E1): proved, with a trusted link

`XBlue/Emit/Correct.lean`: `HoistRel m m'` specifies what `Emit.hoist` builds
(extra wires `_s<k>` assigned a copy of a shared expression before its first
use, uses replaced by the wire; a wire is reused by a later item only while no
variable it reads has been written). `hoistRel_equiv` proves every related pair
equivalent; `hoistSpec` picks a related module (else `m`), and
`hoistSpec_equiv` is the stated theorem. `lowerShared_spec_correct`: the
specified emitted core is equivalent to the rule design.

**Translation validation.** `Emit.emit` now runs `hoistCheck (lowerFast d n) core`
on every emitted core and fails (`Except.error`; `emitRules`/`emitBsc` panic)
when it does not pass. `hoistCheck` decides sharing by structural equality of
a wire's expression with the replaced subterm (`eqA`), and the unwritten-reads
condition; the reference is `lowerFast`, which uses `Expr.toVB`, so the memoized
translation `toVBMemo` is covered by the same check. `Emit.lowerShared_correct`
(`XBlue/Emit/Valid.lean`): whenever the check passes, the emitted core is
equivalent to the rule design (given `Sched.supported`).

**The shell** is proved: `emittedTop_correct` (no `wfCheck` needed; the shell is
related to the core directly, without `flatten`). `Emit.emit` runs `shellShapeb`
(decidable `ShellShape`) and `shellPortsb` (the clock/reset/port-name convention
of `shell`: core `clk` ← first clock or 0, `rst` ← ¬`RST_N` or 0, other inputs by
name and width; a check, not proved: `shellIn` is the map it describes).

**The SV printer** is checked at emit time, not proved: `VB.Design.roundTripText`
(`VB/RoundTrip.lean`, shared with `vb roundtrip`) parses and elaborates the printed
text and compares every module with its reading (interface, registers, memories,
instances, then random states and inputs). `emit` fails if it differs.

**Still trusted:** that `emit` calls the checks (a few lines in `Emit.lean`),
`lowerShared` being opaque (only its checked output is used), the shell
(`Emit.shell`, one instance; its equivalence follows from P7/P8, not stated
here) and the SV printer. The old unchecked trust (hoist's output related to
its input; `toVBMemo` = `toVB`) is gone.

## Simplification of the emitted core (package E2): proved

`Emit.emit` prints `optCore d (lowerShared d n)`, the shared core after
`VB.Module.optimize` (`VB/Opt.lean`): (1) constants and copies (`x = c`, `x = y`) are
folded into their readers, with constant folding, `mux` on a constant condition,
same-width extensions and `zext w e < c` for `c ≥ 2^|e|` simplified on the way
(`VB.optSubst_equiv`), and an item whose whole right-hand side repeats an earlier
item's becomes a copy of it (common-subexpression elimination, `eqA` structural
equality; not for wires that have a name from the schedule); (2) wires nothing live reads are dropped
(`VB.optDce_equiv`); (3) wires read once (or copied by an output) and not rule guards are inlined into their readers (`optSubst_equiv`
again); (4) dead wires again; (5) the wires left are named after the rules
(`<rule>_fire`, `<reg>_after_<rule>`, `<reg>_next`, `XBlue/Emit/Names.lean`;
`VB.renameWires_equiv`: names are not observable). `VB.optimize_equiv` holds
for every module and every inlining/naming policy, because each pass checks at run
time what its proof needs (single assignment in dependency order, `chkSWTopo`,
for the rewrites; nothing live reads a dropped wire) and returns its input
otherwise. `Emit.emittedTopOpt_correct` (`XBlue/Emit/Shell.lean`): the emitted top
with the simplified core is still the rule design, under the same hypotheses as
`emittedTop_correct`.

The proof of the rewrite passes does not follow evaluation order: for a
single-assignment list in dependency order the cycle's environment is the unique
solution of its equations (`VB/Proof/Solve.lean`), and the new items hold in the old
solution because each new right-hand side evaluates like the old one there
(`VB/Proof/OptSolve.lean`, `OptExpr.lean`).

**Measured** (tutorial lessons, CcNoc test designs; Yosys with the flow of
`VB/tools/synth.py`; SV lines and `wire` declarations of the emitted file):

| design | lines | wires | cells after ABC | FF | gates before ABC | coarse cells |
|---|---|---|---|---|---|---|
| 01-counter | 54 → 40 | 9 → 2 | 8 → 8 | 4 | 14 → 14 | 5 → 5 |
| 02-fifo | 108 → 80 | 22 → 8 | 51 → 51 | 39 | 57 → 57 | 29 → 29 |
| 03-arbiter | 74 → 54 | 17 → 7 | 30 → 30 | 2 | 30 → 30 | 10 → 10 |
| 04-gcd | 98 → 82 | 20 → 12 | 128 → 128 | 17 | 182 → 182 | 24 → 24 |
| 05-multiplier | 98 → 78 | 16 → 6 | 331 → 331 | 42 | 369 → 369 | 8 → 8 |
| 06-cacheline | 172 → 124 | 52 → 28 | 54 → 54 | 8 | 76 → 76 | 52 → 52 |
| 07-pipeline | 98 → 80 | 19 → 10 | 31 → 31 | 26 | 38 → 38 | 14 → 14 |
| 09-matrix-arbiter | 66 → 56 | 17 → 12 | 21 → 21 | 5 | 41 → 41 | 34 → 34 |
| 10-blocking-cache | 211 → 169 | 54 → 33 | 202 → 202 | 71 | 215 → 215 | 37 → 37 |
| 11-mshr | 162 → 126 | 44 → 26 | (memories) | | | 43 → 43 |
| CcNoc TFifo2 | 165 → 115 | 38 → 13 | 67 → 67 | 18 | 70 → 70 | 32 → 32 |
| CcNoc TSBypass4 | 235 → 177 | 64 → 35 | 153 → 137 | 39 | 172 → 172 | 86 → 86 |
| CcNoc TSized6 | 221 → 171 | 57 → 32 | 190 → 190 | 57 | 200 → 200 | 88 → 88 |
| CcNoc output-port arbiter | 150 → 120 | 50 → 35 | 92 → 92 | 15 | 132 → 132 | 112 → 112 |
| CcNoc core | 1114 → 940 | 407 → 320 | 12,786 → 13,608 | 4,406 | 12,532 → 12,532 | 863 → 863 |
| CcNoc L2 slice | 566 → 438 | 182 → 118 | 242,176 → 241,627 | 141,419 | 168,873 → 168,873 | 243 → 243 |
| CcNoc L1 NB (1 MSHR) | 1193 → 913 | 453 → 313 | 236,799 → 236,468 | 75,718 | 170,506 → 170,506 | 735 → 735 |
| CcNoc L1 + FIFOs | 1367 → 1165 | 477 → 376 | 129,140 → 134,549 | 77,858 | 109,473 → 109,473 | 735 → 735 |
| CcNoc router | 1983 → 1651 | 719 → 553 | 132,191 → 142,512 | 51,697 | 171,821 → 171,820 | 1,366 → 1,366 |

The netlist Yosys builds before ABC (coarse cells, FFs, generic gates) is the same size
before and after on every design (one gate fewer on the router). ABC's result is not stable
under changes that leave that netlist alone: propagating constants in the CcNoc core moves it
by +6% (named `_init` wires versus inline constants), reordering the baseline's `assign`s by
0.2-0.4%, and the post-ABC cells of the large designs differ by -10% to +8% either way.

**Trusted, additionally:** that `emit` calls `optCore` (a line in `Emit.lean`); the
printer's omission of declarations of variables no item mentions (the round trip
check still runs); that `optNames` makes the names distinct (`wellNamed` is checked
again on the simplified core).

## Pruning (package P1): proved

`Prune.lower_run_outs` in `XBlue/Prune/Lower.lean` (statement as originally stated): `Lower.step_spec` makes `StateRel` a bisimulation, `machine_outs_eq` compares the pruned and original rule machines along `Prune.execution`, using `Prune.outputs_equal`.

## CcNoc hand-optimized modules (packages O1–O2)

`Examples/CcNoc/Opt/` has two hand-optimized SystemVerilog modules,
`RouterOpt.sv` and `CoreOpt.sv`, co-simulated against the lowered router
and core (see its `PLAN.md`). The old proofs were built on the removed
VBlue; restated on VB:

* **O1 (done)** `vb lean --top T --ns NS --out F FILE…` (`VB/Lean.lean`, `VB/Main.lean`) prints the elaborated design as a Lean file; `--check` compares an existing file with the elaborator's output. `Opt/RouterOpt.lean` (`mkRouter_opt_core`, 313 items, 117 registers) and `Opt/CoreOpt.lean` (`mkpipelined_opt_core`, 502 items, 257 registers) are generated this way, each elaborates in about 6 s, and `--check` passes. Regenerate with `vb lean --top mkRouter_opt_core --ns XBlue.Examples.CcNoc.Opt.RouterOpt --out Examples/CcNoc/Opt/RouterOpt.lean Examples/CcNoc/Opt/RouterOpt.sv` (likewise the core). Original text:
* **O1 (tooling, not a proof)**: a `vb lean` command that prints an
  elaborated `VB.Module` as a Lean literal (`def source : VB.Module := …`),
  so that `RouterOpt.sv`/`CoreOpt.sv` become `Opt/RouterOpt.lean`/
  `Opt/CoreOpt.lean`. (`VB.Elab` is `partial`, so the literal must be
  generated, then checked against the source by `vb roundtrip`.)
* **O2** (one file per module, `Opt/Corr/<X>.lean`):

```lean
theorem XBlue.Examples.CcNoc.Opt.Corr.router_equiv :
    VB.Mealy.Equiv (XBlue.Lower.lower XBlue.Examples.CcNoc.mkRouterTest.design "mkRouter").flatDen
      XBlue.Examples.CcNoc.Opt.RouterOpt.source.flatDen
theorem XBlue.Examples.CcNoc.Opt.Corr.core_equiv :
    VB.Mealy.Equiv (XBlue.Lower.lower XBlue.Examples.CcNoc.mkpipelinedTest.design "mkpipelined").flatDen
      XBlue.Examples.CcNoc.Opt.CoreOpt.source.flatDen
```

  The bisimulation is register equality through `<X>Opt.map.json` and, for
  the core, FIFO2's invariant (`inv/mkpipelined.inv`). Every optimization is
  combinational, so the step is a per-register, per-output combinational
  equivalence: `VB.Module.equiv_of_evalComb`-style reasoning and
  `bv_decide` on narrow cones, width-generic lemmas on flit-wide data. With
  L4 this gives the optimized modules ≡ the XBlue designs.

### O2 status and plan (not proved)

Nothing of O2 is proved yet; no statement was found false. What stands in the way:

1. **The left side is not a term yet.** `lower mkRouterTest.design "mkRouter"` is the
   reference lowering, which the comments of `XBlue/Lower/Fast.lean` call slow in the
   kernel; the lowered router has 51,692 flip-flop bits and 1031-bit flits. Before any
   proof one must know whether the kernel can evaluate it. Recommended route: print the
   output of `lowerFast` with `VB.Lean.moduleDef` (compiled code, cheap), prove
   `lowerFast d n = lower d n` (L5) and that the literal equals `lowerFast d n` (by
   `rfl`/`decide +kernel` if the kernel copes, otherwise by a verified printer), and state
   `router_equiv` through the literal. (The XBlue library needs a full Mathlib build in a
   fresh worktree, which took over an hour here; this was the limit of this session.)
2. **The bisimulation is a function.** Every optimized register is a slice or entry of a
   lowered one (`<X>Opt.map.json`: 65 entries for the router, 224 for the core), so
   `f : FState → FState` (lowered state to optimized state, via `getD`/`extractLsb'`) exists.
   Use `Mealy.Bisim` with `R s t := f s = t ∧ Inv s` (`Inv` trivial for the router,
   FIFO2's `empty_reg ∨ full_reg` for the core; `Equiv.of_map` does not apply as it needs
   the step lemmas for all states). Obligations: `Inv` initial and preserved (a combinational
   fact per FIFO2); initial states related both ways (`okState` unfolds per variable,
   `FlatState.okState_iff` style); per output and per register slice, the optimized cone
   equals the lowered cone at related states.
3. **The cones.** Both modules have a single flat comb list (router: 313 optimized items;
   the lowered one has one temporary per bind). Recommended proof method: a verified
   checker, not per-cone tactics. Define symbolic inlining of the comb items of a module
   into hash-consed expression DAGs over (inputs, registers) with a soundness theorem
   (`Sol`/`sol_eval` of `VB/Proof/Solve.lean` already characterises the environment of a
   SingleWriter+Topo list; `Expr.rename` machinery of `FlatRename.lean` handles variable
   substitution), then compare the DAG node of every output and every next-register slice;
   identical nodes close by `rfl`, and only the genuinely rewritten cones (core: FIFO2 data0
   under `Inv`, the carry-free comparators `sum_eq`, `nextPc + 4`; router: the mux trees)
   are left. Narrow ones: `bv_decide`. Flit-wide ones: lemmas generic in the width,
   by cases on the selects (`BitVec.ofBool`, `BitVec.extractLsb'` lemmas of `XBlue/Core/Memory.lean`).
4. **Order.** Router first (no invariant, no arithmetic), then the core. The core is the
   lowered core with five local rewrites (`gen_core.py`), so after step 3 only those cones
   remain; the earlier VBlue attempt closed them in 37 minutes/13 GB.

#### O2 measurements (router; `Opt/Corr/Router.lean`)

* `lowerFast mkRouterTest.design "mkRouter"` has 416 variables, 336 comb items, one
  clocked block, no memories (arrays are wide registers, e.g. `r_inputBuffer_0_ff_arr`,
  3093 bits; the optimized module splits them into three 1031-bit registers).
* **Printing it as a tree is hopeless (17 MB; five items of 3.3 MB), but as a DAG it has
  2,619 distinct expression nodes.** The kernel evaluates the fast lowering and a full
  traversal of it in about 30 s (`decide +kernel`), so no literal of the left side is
  needed: state the checker on `lowerFast d n` itself. `router_equiv_of_fast` (proved)
  reduces `router_equiv` to the `lowerFast` form by `lowerFast_eq`.
* Optimized and lowered router together: 4,560 DAG nodes after inlining. Ports are
  identical (same names, widths, order); 65 optimized registers map to slices of lowered
  ones (`map.json`), the others are same-named. After `extract`/`concat`/`mux`
  normalization 0 of 27 outputs and 6 of 117 register next-values are syntactically equal;
  the remaining cones have 600-700 DAG nodes each and read up to 37,286 leaf bits. So the
  proof is genuinely semantic: no cheap structural shortcut.
* Consequence for the method. Whole-cone `bv_decide` is the 37-minute, 13 GB route; the
  data bits (1031-bit flit lanes) are independent, so the cones should be split into
  control (1-bit/narrow, `bv_decide`) and lane-generic data lemmas (the lane `i` of every
  data node is a function of lane `i` of its data operands and of the controls).
  Pipeline to build: (1) `vb lean --spec` printing `svOut`/`svNext_x` as let-shared
  `BitVec` terms (the generator of `tools/vb/ImportVB.lean` on branch `boom-vb` does this
  for BOOM, with `kernel_rfl` against `Module.flatDen`); (2) the same for the lowered side
  from `VB.Lean`'s DAG; (3) per-cone lemmas.
