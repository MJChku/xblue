# Arrays in explicit rule schedules

`Sig.arrs` lists `(addressWidth, dataWidth)` pairs. An array has `2^addressWidth`
words. `Design.arrNames` gives its hardware name. The scalar `Write` type is
unchanged; `Action.arrayWrites` adds an ordered list of ports with an enable,
address, data and optional byte mask. Mask bit zero selects the low byte; a
partial final byte is supported.

`State.arrs` is the cycle's starting memory; `State.next` accumulates edge
updates. Reads always use `arrs`, even after an earlier write in a `≫` chain.
Registers and wires retain their existing within-cycle forwarding. All the
expressions of one action use that action's prestate. Later array ports win on
overlapping enabled bytes. `Sched.WF` requires the two sides of `∥` to write
disjoint arrays, in addition to disjoint registers and wires.

`Design.cycle inputs registers arrays` returns the cycle's outputs and updated
registers; use its `next` field as the next cycle's memory. The last argument
defaults to zero for compatibility with scalar designs. This convenience is
not a claim that physical SRAM powers up at zero.

## Representation and proof boundaries

The rule evaluator keeps an array as one packed `BitVec` (`XBlue/Core/Memory.lean`).
`Memory.readVal_eq_word` and `writeVal_eq_word` connect it to the
word-addressed view `Memory.WordMemory` without expanding every memory bit;
address scaling (`offsetVal_toNat`) is proved not to wrap.

`Netlist.compile_correct` covers arrays and masks. Netlists carry ordered
`AW` ports rather than a chain of enormous packed-memory temporaries.
The lowering (`XBlue/Lower.lean`) turns each array into a `VB` memory of
`depth` words: reads are `VB.Expr.mem`, each write port a nonblocking write
of the addressed word (lane by lane under a mask, so a later port keeps the
lanes an earlier port wrote), in port order. Arrays have no reset. The
correctness theorem relating the lowered memories to the packed arrays is
package L3 of `docs/proof-todo.md`. Emission prints the memories as
`logic [W-1:0] name [0:N-1]`, indexed reads and ordered indexed writes.

Reproduce the module text with
`XBlue.Examples.Dcache.DataArrayWay512x64.toSV` (an `Except String String`).
The emitted core keeps the latched-address register and the unpacked `Memory`
array; its small shell connects `RW0_clk` and ties the scalar reset low.

Targeted build:

```sh
lake build XBlue.Lower XBlue.ArrayRegression \
  XBlue.Examples.Dcache.DataArrayWay512x64 \
  XBlue.Examples.FifoContract XBlue.Examples.Dcache.Common
```

The principal correspondence and word-memory theorems audit to
`propext`, `Classical.choice`, and `Quot.sound` only (some need fewer).
No new axiom declarations, `sorry`, or native decision certificates are used.

The checked-in SRAM comparison harness is separate from the scalar-leaf harness:

```sh
python3 Examples/Dcache/arrays_sim/run.py
```

It rebuilds the macro, emits it through `Lower.lower` and `toSVChecked`, asserts
that the SV declares an unpacked 512×64 memory, compiles both modules with
Verilator, and compares them. The first 1,536 cycles read all initial words,
write all words, and read them back; the remaining cycles use a reproducible
xorshift PRNG. `--seed`, `--cycles`, and `--reference` select alternate runs.
Only the reference SV is read; all outputs and the command/hash receipt go to
`.lake/array-sim/`. The harness never assumes physical SRAM starts at zero.
