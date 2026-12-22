# VB: a clean-room embedding of synthesizable SystemVerilog

`VB` (namespace `VB`) is the SystemVerilog embedding of xblue: the target
of XBlue's lowering and the side against which designs are compared with
existing SystemVerilog. It is written from IEEE 1800-2017 and the design
below; its lexer/parser (`VB/Parse/`) reads the Verilog subset that firtool
emits, with `always_ff`, `always_comb` and size casts `N'(e)`. `VB` imports
nothing outside Lean core/Std.

## Files

| File | What |
|---|---|
| `Parse/` | lexer, parser, source syntax (`SModule`) |
| `Ops.lean` | operators and their bit-vector meaning (no other dependency; shared with XBlue's expressions) |
| `Syntax.lean` | the elaborated AST: width-indexed `Expr w`, `LVal`, `Stmt`, `CombItem`, `Module`, `Design` |
| `Elab.lean` | elaboration: parameters, declarations, IEEE §11.6–11.8 widths and signedness, `case`→`if`, registers/memories, instances |
| `Sched.lean` | topological order of combinational items, loop rejection, output→input dependency summaries |
| `Mealy.lean` | Mealy machines, `run`/`outs`, `Bisim`, `Equiv` (equivalence relation, traces) |
| `Sem.lean` | the denotation: `Expr.eval`, `Stmt.exec`, `Module.den`, `Module.flatDen`, `Design.den` |
| `Flatten.lean` | inlining of instances |
| `OptDef.lean`, `Opt.lean`, `Proof/Opt*.lean` | verified simplification of single-assignment modules: constant folding, `mux` with a constant condition, replacing wires by their definitions (copies, constants, small single-use wires), dead-wire elimination, renaming; `Opt.optimize_equiv` (see below) |
| `Sim.lean` | `Module.step`/`simulate` (= `flatDen`, proved), random stimulus |
| `Emit.lean` | SystemVerilog emission |
| `Theory.lean` | hierarchy congruence, flat = hierarchical for leaf modules, `sameState` lemmas, a `bv_decide` example |
| `Main.lean` | `lake exe vb elab|sim|emit|roundtrip|flatcheck` |
| `tools/` | `cosim.py` (VB vs Verilator), `synth.py` (Yosys), batch scripts |
| `PLAN.md` | unproven theorems as proof packages; the phase-2 migration |

## Scope

Synthesizable RTL as firtool and the XBlue lowering emit it:

* modules with ANSI ports and parameters (resolved at elaboration; a
  module is specialized per parameter assignment);
* `wire`/`reg`/`logic` bit vectors, packed arrays (flattened, element at the
  left bound most significant), unpacked arrays: a memory if a clocked block
  writes it, otherwise a flattened vector (assignment patterns allowed);
* `assign`, `always_comb` (also `always @*`), `always_ff`/`always
  @(posedge c)`; blocking assignments in `always_comb`, nonblocking in
  clocked blocks; `if`, `case`; module instances with named connections;
* expressions: all of Table 11-1 except `**`, `$signed`, `$unsigned`,
  `$clog2`, size casts, concatenation, replication, bit/part/indexed selects
  (static and run-time).

## Semantics

Two-state and denotational. A module denotes a synchronous Mealy machine
(`VB.Mealy`):

* **State**: every register (a variable written by a clocked block) and every
  memory word, plus the states of the instances.
* **Combinational function** `out : State → Input → Output`: start from
  inputs, register values, and 0 for every other variable; evaluate the
  combinational items in their schedule order (an `assign` writes its
  target, an `always_comb` block resets its targets to 0 and runs its body
  with blocking writes, an instance output item evaluates the instance's
  output function on the current values of its inputs); read the outputs.
  The schedule is a topological order of the variable dependencies; a
  combinational loop is rejected at elaboration. Instance outputs depend only
  on the inputs their child's summary lists, so feedback through an instance
  is a loop only if it is one at port granularity.
* **Next state** `next : State → Input → State`: run every clocked block, in
  order, on the cycle's environment. Reads see that environment (and the
  memories at the start of the cycle); nonblocking writes accumulate into the
  next state, later writes winning bit by bit; instances step on their final
  inputs.
* **Initial states**: any state of the right shape whose registers with a
  declaration initializer hold it (synthesizable SV has no reset state other
  than what reset logic computes).

Procedural blocks are run by a big-step evaluator (`Stmt.exec`), a total
function. Every function in `Sem.lean` is total and executable; the simulator
runs exactly them (`Module.step_out`, `Module.step_next`,
`Module.simulate_eq`).

Expressions follow §11.6–11.8: self-determined width and signedness
(`Elab.selfTy`), context propagation (`Elab.elabAt`), sign extension iff the
context type is signed, assignment context `max(lhs, rhs)` then truncation.
Every width change is a node of the width-indexed AST (`zext`, `sext`,
`extract`, `dynExtract`), and signed operators are separate constructors.
Out-of-range reads (bits, words) are 0, out-of-range writes are dropped;
division and remainder by 0 are 0 (as Verilator); `x`/`z` literal bits are 0.

**Hierarchy** is composition: `Module.den m kids` takes the instances as
Mealy machines; `Design.den` ties the knot by depth. `Module.den_congr`
(proved) says equivalent instances give an equivalent parent. **Flattening**
(`VB.flatten`) inlines instances; `flatten_sound` (`VB/Proof/FlatSound.lean`)
proves the flat module equivalent to the hierarchy for well-formed designs,
and `vb wfcheck` checks that condition (`Design.wfCheck_sound`).
`vb flatcheck` also compares the two by simulation.

**Simplification** (`VB.Module.optimize`, `VB/Opt.lean`): on a module whose
combinational items each assign a whole variable once, in dependency order
(`chkSWTopo`), the cycle's environment is the unique solution of the items'
equations (`Proof/Solve.lean`), so right-hand sides may be rewritten as long as
each new one evaluates, in the old solution, to the old one (`Proof/OptSolve.lean`,
`optSubst_equiv`); wires nothing observable reads are dropped (`optDce_equiv`,
agreement on live variables); names are not part of the meaning
(`renameWires_equiv`). The passes check their preconditions at run time and
return their input when one fails, so `optimize_equiv : Equiv (m.optimize …).flatDen
m.flatDen` holds for every module and every policy (which wires to inline, what
to call them: unverified code). The printer leaves out the declarations of
variables nothing mentions.

**Equivalence** `Mealy.Equiv M N`: a bisimulation relating initial states
both ways (equal outputs on every input, preserved by steps). It is an
equivalence relation and implies equal output traces. When both sides have
the same state (`Equiv.sameState`, `Module.equiv_of_evalComb`), it reduces to
equality of the combinational functions, which for fixed widths is a
`bv_decide` goal (`Theory.addComm_equiv`).

## What is excluded, and why

* **The event queue, delays, `initial` with timing, `#`, `wait`, events,
  `fork`.** IEEE 1800's stratified event semantics only distinguishes
  designs that are not synthesizable: races between blocks, zero-delay
  glitches, combinational loops, latches. For synthesizable RTL with one
  clock, the event-driven and cycle semantics agree, which is why a cycle
  simulator (Verilator) and synthesis agree with it. VB therefore models only
  the cycle.
* **`x`/`z` (four-state).** Synthesis assigns them arbitrary values; VB fixes
  0. firtool's randomized initialization is under `ifdef`s that are not
  taken.
* **Latches, combinational loops** (rejected; an incomplete `always_comb`
  reads 0 rather than inferring a latch), **multiple clocks** (every clocked
  block is taken to be driven by the one clock; firtool's `R0_clk`/`W0_clk`
  memory ports are all the core clock), **negedge** (rejected),
  **asynchronous reset** (`posedge clock or posedge reset` is taken as
  synchronous, with a note on the module: exact when reset is synchronous to
  the clock), **blocking assignments in clocked
  blocks** (rejected), `inout`, functions/tasks, `generate`, interfaces,
  structs (none occur in firtool output or the XBlue lowering).

## Validation (this machine, 2026-11-14)

The reference core below is a 356-module out-of-order RISC-V core as
firtool emits it (not distributed here).

* **Parse + elaborate**: every module of the reference core (each as a top,
  including a parameterized one) and every CcNoc emitted file (`mkTop_xb`
  and the `cosim/`/`ppa/` `_xb` files, `Opt/RouterOpt.sv`,
  `Opt/CoreOpt.sv`): no failures. 33 async-reset blocks noted.
* **VB vs Verilator 5.020** (`tools/cosim_ccnoc.sh` and a batch for the
  reference core; 10 000 random cycles each, outputs compared every cycle):
  26 of 27 selected reference-core modules (reorder buffer, load/store unit,
  MSHR, issue unit, CSR file, decoder, floating-point divider, …) agree on
  every cycle, and all 9 CcNoc modules (`mkCache`, `mkL1Wrap`,
  `mkOutPortArbiter`, `mkpipelined`, `mkRouter` and their hand-optimized
  versions). The fetch target queue differs in 3.6% of cycles on one output,
  `io_bpdupdate_bits_target <= _GEN_25[bpd_idx + 4'h1]`: an index is
  self-determined (IEEE 1800 §11.5.1), so the 4-bit sum wraps (as Chisel's
  `+` does), and VB reads entry 0; Verilator 5.020 computes the index at 32
  bits and reads 0 out of range. On VB's own emission (which spells the index
  out) Verilator agrees with VB.
* **Emission**: `vb roundtrip` emits all of the reference core (6.9 MB),
  reads it back and compares every module with its reading on random states
  and inputs (instances replaced by the same pseudo-random functions on both
  sides): 356/356 agree; likewise all 14 CcNoc files
  (`tools/ccnoc_checks.sh`). Verilator on the emitted, flattened SV agrees
  with VB for 10 000 cycles on all 27 selected modules. Yosys 0.70 (`synth`)
  accepts the emitted hierarchical SV of the 27 modules and the 9 CcNoc
  designs (`tools/synth.py`; e.g. an issue slot 634 cells, `mkRouter_xb`
  204 822).
* **Flattening**: `vb flatcheck` (hierarchical `Design.den` against the
  flattened module, random inputs) agrees on 20 modules for 300 cycles and
  on `IssueUnitCollapsing` (12 `IssueSlot`s) for 40; the hierarchical
  semantics re-evaluates an instance per output port, so it is a reference,
  not a simulator.
