<!-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE. -->

# Standalone BOOM core

`Examples.Boom.mkBoomCore.design` implements a one-wide, out-of-order RV64 core in XBlue rules. Start at [Core.lean](Core.lean) to see how a micro-op goes from decode through rename and dispatch, how branch repair and writeback cross the execution units, and how the schedule orders combinational results before register updates.

| Source | Hardware |
|---|---|
| [Control](Control) | RV64GC instruction decode, CSRs, traps and interrupts |
| [Rename](Rename) | Integer and FP maps, free lists, busy tables, dispatcher, branch masks and the 32-entry reorder buffer |
| [Issue](Issue) | Collapsing issue queues, register files, register read and operand bypass |
| [Exec](Exec) | Integer ALU, branch resolution, address generation, multiply/divide and integer-to-FP execution |
| [FPU](FPU) | FP issue and register read, recoding, conversion, comparison, fused multiply-add, divide/square root and rounding |

The standalone boundary exposes 356 ports (662 input bits and 1,875 output bits). The fetch unit supplies instructions through `io_ifu_*`. The memory issue queue and address unit send work to the external LSU through `io_lsu_*`. The tile, caches, page-table walker and memory system are outside this example. The design occupies about 8,300 lines in 41 Lean files, including the shared micro-op format and fixed-priority writeback arbiter.

## Build and emit

From the package root, build the example with `lake build Examples.Boom.Core`. A full `lake build` also checks the existing release targets and the generic PPA optimizer axiom audit.

```sh
lake exe boom-sv BoomCore_rules.sv
lake exe boom-sv --plain BoomCore_plain_rules.sv
```

Both files expose the same `BoomCore_rules` top, clock and reset. The default uses a sign-corrected multiplier, four-way decoded lanes, eight-bit carry groups and wide muxes with a shared low select. Plain mode uses VB's original folding, substitution, dead-code elimination and wire naming. Each mode checks the schedule, lowering, shell, port convention and printed SystemVerilog round trip before writing the output.

The configuration is defined in [VB.Opt.PPA.PPARewrite](../../VB/Opt/PPA/PPARewrite.lean). The generic correctness theorems cover every setting. The end-to-end emitter contract is [XBlue.Emit.emittedTopOptPPA_correct](../../XBlue/Emit/PPA.lean), and the [axiom audit](../../Tests/PPAAxioms.lean) runs during the release build.

## ASAP7 results

Both cores went through the same ORFS ASAP7 flow (Yosys synthesis, OpenROAD placement and clock tree), then were routed with [blue-route](../../BlueRoute/README.md). Timing and power are from RC extraction of the routed layout.

| | Optimized (`boom-sv`) | Plain (`boom-sv --plain`) |
|---|---:|---:|
| Setup Fmax | **540 MHz** | 438 MHz |
| Cell area | 29,872 µm² | 29,777 µm² |
| Cells / flops | 255,650 / 25,167 | 256,587 / 25,167 |
| Power (default activity) | 78.6 mW | 78.8 mW |
| DRC markers / opens | 0 / 0 | 0 / 0 |

The rewrites raise Fmax by 23% for 0.3% more cell area. Yosys proves each emitted core equivalent to its reference netlist.
