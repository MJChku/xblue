<p align="center"><img src="assets/logo.png" alt="xblue" width="420"></p>

# xblue

Hardware written as rules in the XBlue language (Bluespec-style syntax,
explicit schedules, no scheduling logic), lowered to plain SystemVerilog,
with proofs in Lean 4.

XBlue is a rule-based hardware description language embedded in Lean: a
design is a set of guarded atomic rules with a designer-written schedule,
written in a Bluespec-style syntax (`xblue module … endmodule`). VB is its
SystemVerilog embedding: a Lean model of synthesizable SystemVerilog with a
denotational (Mealy machine) semantics, a parser and elaborator, a
simulator and an emitter. XBlue designs lower to VB modules and are emitted
as SystemVerilog through VB.

| Library | What it is |
|---|---|
| `VB` | The SystemVerilog embedding (`VB/README.md`): width-indexed syntax, IEEE 1800 elaboration, semantics as Mealy machines, hierarchy congruence, simulator (`= semantics`, proved), emitter, `lake exe vb`. |
| `XBlue` | Guarded atomic rules with designer-written schedules (`≫`, `∥`), the Bluespec-style syntax (`XBlue/BSV.lean`), lowering to VB (`XBlue/Lower.lean`), emission (`XBlue/Emit.lean`). |
| `Examples` | Standalone BOOM out-of-order core, CcNoc cache-coherent system, and language examples (`Examples/`). |
| `BlueRoute` | `brx`, a sign-off-clean detailed router (C++, `BlueRoute/README.md`; ASAP7 supported today): routes a placed DEF to a routed DEF with zero DRC markers, deterministic at any thread count. |

xblue is by Jiahui Ye and Jiacheng Ma, under the MIT License (see
`LICENSE`); third-party material is listed in `NOTICE`.

## BOOM

The flagship example is a one-wide RV64 out-of-order core with integer and FP rename, three issue queues, a 32-entry reorder buffer and a pipelined FPU. Emit its optimized SystemVerilog with `lake exe boom-sv BoomCore_rules.sv`. [Design, optimizer settings and plain emission](Examples/Boom/README.md).

## Writing a design

```lean
import XBlue.BSV

xblue module mkCounter;
  input Bool reset;
  Reg#(Bit#(4)) count <- mkReg(0);
  Bool full = count == 15;
  method Bool io_full = full;
  rule tick (!full);
    count <= count + 1;
  endrule
  rule clear (reset);
    count <= 0;
  endrule
  schedule tick ≫ clear;
endmodule
```

This defines `mkCounter.design : XBlue.Design _`. The header of
`XBlue/BSV.lean` lists the supported Bluespec and where it differs.
`XBlue.Sim` runs a design cycle by cycle; `XBlue.Emit.emit` prints it as
SystemVerilog (the lowered core inside a wiring-only shell with the design's
port names).

Lean helpers a design calls at elaboration time (a call to an undeclared
name, a table, a bit pattern) should reduce in Lean's kernel, so that proofs
can check designs with `decide +kernel`: use structural recursion (or a fuel
argument), not `partial def` or `termination_by`. `kernel_lint d`
(`XBlue/Lib/KernelLint.lean`) checks that every leaf of design `d` reduces.

## Lowering and its proofs

`XBlue.Lower.lower d` compiles the schedule to straight-line code
(`XBlue.compile`, proved equal to the rule semantics by `compile_correct`)
and prints it as a `VB.Module`: one assignment per value, one clocked block
with the registers' flops and the arrays' write ports (arrays become
SystemVerilog memories). Proved: the end-to-end theorem
`lower_correct : Mealy.Equiv (lower d).flatDen (ruleMachine d)` for every
design whose schedule is `Sched.supported` (`XBlue/Lower/Correct.lean`), the
equality of the fast and reference lowerings (`lowerFast_eq`,
`XBlue/Lower/FastEq.lean`), and the parts they rest on: the expression
translation (`Expr.eval_toVB`), the compiler (`compile_correct`), the memory
model (`XBlue/Core/Memory.lean`). Not yet proved: the emitter's subexpression
sharing, pruning on the lowered module, and the hand-optimized CcNoc
modules. `XBlue.LowerCheck.agree` tests
a lowering against its rule design by simulation.

## Examples

* `Examples/BSV/`: small designs, one per language feature.
* `Examples/CcNoc/`: the tutorial. A two-core RISC-V system with
  MSI-coherent L1 caches, a directory L2, a network-on-chip and main memory,
  ported rule for rule from Bluespec, co-simulated against bsc's Verilog,
  redesigned with a non-blocking L1, and measured (`CcNoc/README.md`).
* `XBlue/Lib/Queue.lean`: a parametric queue, used by the decoupled-channel
  example.
* `XBlue/SmallStep/`: per-rule small-step lemmas generated for a design.
* `Examples/Fifo*.lean`: a FIFO, its contract, and a component proof.

## Tools

`lake exe vb elab|sim|emit|roundtrip|flatcheck …` runs VB on SystemVerilog
files (`VB/README.md`).

## Building

The Lean libraries:

```sh
lake build                 # VB, XBlue, Examples, Tests and the vb executable
lake build Examples.CcNoc.Top
```

Each XBlue Lean process may use up to 28 GiB (`-M 28672`, set in
`lakefile.toml`).

The router (C++17, OpenMP; no Lean needed):

```sh
cd BlueRoute && make -j16 brx
./brx --lef-dir /path/to/asap7/lef --def placed.def --out routed.def --threads 16
```

To use it inside an OpenROAD-flow-scripts flow instead of TritonRoute, see [BlueRoute/README.md](BlueRoute/README.md#run).
