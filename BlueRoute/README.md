# blue-route

blue-route is a detailed router: it turns a placed DEF into a routed DEF with zero DRC markers. Layers, tracks, vias and pins come from the LEF; the design rules are a calibrated rule set per technology. The supported technologies today are ASAP7 (7 nm predictive PDK) and Nangate45 (FreePDK45); see Limits.

It does all of the routing itself:

- pin access
- global planning
- construction
- refinement
- DRC closure

It does not call OpenROAD's global or detailed router, and it does not read route guides.

Runs are deterministic. The same input and seed give a byte-identical DEF at any thread count.

## Results

Chisel BOOM `BoomCore` on ASAP7: 263,936 standard cells (25,228 flops), 269,697 nets, no macros. Both routers start from the same placed and timing-repaired design.

| Router | Threads | Routing wall | DRC markers | Opens | Shorts | Wirelength (µm) | Vias |
|---|---:|---:|---:|---:|---:|---:|---:|
| OpenROAD (global + detailed route) | 16 | 1,566 s | 1,187 | 0 | 0 | 1,365,247 | 2,554,288 |
| **blue-route** | 16 | **78 s** | **0** | 0 | 0 | **1,363,359** | **2,094,509** |

- **DRC markers** are counted by OpenROAD's `drt::check_drc` over the whole die (tiled, deduplicated). OpenROAD's detailed router reports 0 internally on this run.
- The OpenROAD time is global routing (164 s) plus detailed routing (1,402 s), stock ORFS ASAP7 settings. Timing repair after global routing is not counted; the shared input already includes it.
- Peak memory: OpenROAD 35 GB, blue-route 3.0 GB.
- Each router was timed on an otherwise idle Linux server. blue-route's output is identical at any thread count.

## Requirements

- Linux on x86-64
- g++ with C++17 and OpenMP
- zlib
- The ASAP7 LEFs, which ship with OpenROAD-flow-scripts in `flow/platforms/asap7/lef/`:
  - `asap7_tech_1x_201209.lef`
  - `asap7sc7p5t_28_R_1x_220121a.lef`

No Python, no OpenROAD, and no pre-converted files are needed to run brx on its own. The ORFS hook needs ORFS.

## Build

```sh
make -j16 brx                                     # builds ./brx
ASAP7_LEF_DIR=/path/to/asap7/lef make test        # unit tests, plus native-reader and CLI tests
```

## Run

There are two ways to use blue-route: inside an OpenROAD-flow-scripts (ORFS) flow, or on its own on a placed DEF.

### In OpenROAD-flow-scripts

Tested with the ORFS `gcd` and `aes` ASAP7 designs, from synthesis to final GDS.

For an ORFS ASAP7 design, add two lines to the design's `config.mk` (or pass them on the `make` command line):

```make
export BRX = /path/to/BlueRoute/brx
export PRE_DETAIL_ROUTE_TCL = /path/to/BlueRoute/orfs/brx_route.tcl
```

Then run the flow as usual, for example `make DESIGN_CONFIG=./designs/asap7/aes/config.mk`. The hook replaces TritonRoute in step `5_2_route`:

1. ORFS loads `5_1_grt.odb` (placed, timing-repaired, globally routed).
2. The hook writes it as DEF and routes it with brx, using `NUM_CORES` threads and the design's LEFs (`TECH_LEF`, `SC_LEF`, `ADDITIONAL_LEFS`).
3. It builds `results/.../5_2_route.odb` from the routed DEF.
4. ORFS continues with fill, final reports and GDS as usual.

The brx log is `logs/.../5_2_brx.log`, and the routed DEF stays in the results directory as `5_2_brx_routed.def`.

### Standalone

```sh
./brx --lef-dir /path/to/asap7/lef --def placed.def --out routed.def --threads 16
```

`--lef-dir` reads the technology LEF from the directory, plus only the cell and macro LEFs that the DEF places. To list LEF files yourself, use `--lef FILE` once per file, technology LEF first:

```sh
./brx --lef asap7_tech_1x_201209.lef --lef asap7sc7p5t_28_R_1x_220121a.lef [--lef macro.lef ...] \
      --def placed.def --out routed.def --threads 16
```

- `--threads` is 1 to 128, and defaults to 16. The output is the same for any thread count.
- `--seed` defaults to 701.
- `./brx --help` lists the options.
- The input is a placed DEF with no signal routing, such as ORFS's `5_1_grt` or `4_cts` result written with `write_def`. A net that already has signal routing stops the run with an error naming that net, and nothing is written.
- The reader keeps fixed power routing, special vias, blockages, IO ports and nondefault rules.
- The output keeps everything in the input DEF, and adds the routing of every signal net.
- A run prints the input-read time separately; it is about 6 s for `BoomCore`.

There are no tuning options. All limits are formulas of the design size. [CONFIG.md](CONFIG.md) documents them.

## Checking a result

blue-route is judged with OpenROAD's checker. The checker is not part of this tool.

- `drt::check_drc` on the whole die, tiled so no rule type hits the 10,000-marker cap
- connectivity: opens and shorts
- placement unchanged against the input DEF
- for timing, RC extraction followed by STA

## Current scope and limits

- **Two technologies so far: ASAP7 and Nangate45.** Layers, tracks, vias, pins and rules come from the LEF at run time, and the rule set is checked against `drt::check_drc` and the KLayout decks on both. A LEF rule it doesn't model stops the run with an error rather than risk an illegal route. Another PDK needs its rules checked first.
- **Clock nondefault rules.** CTS clock nets keep their NDR (double width and spacing), as TritonRoute does.
- **Routing layers.** By default, from the layer above the cell pin layer to the top layer whose rules brx models (ASAP7: M2–M7; M1 only for pin access). `--layers` picks the range.
- **Macros.** Designs with SRAM macros route clean on the ORFS ASAP7 references we test (`riscv32i`, `swerv_wrapper`, `cva6`), but macro pin access has seen less testing than standard cells.

## How it works

1. **Pin access.** The least flexible terminals go first. Each terminal reserves a DRC-fitted M2 stub together with an M3 landing.
2. **Planning and construction.** Coarse pattern planning feeds skeleton growth, twig packing, and attachment on real tracks.
3. **Refinement.** 18 moves sit behind one `Move` interface: rebuild, branch, slide, transfer, fastExchange, exchange, cut, relayer, group, vacancy, box, repack, pair, strip, channel, tight, bundle and cycle.
   - Each move proposes a private change to one or more nets.
   - A single legality module checks the whole proposed set before it is published.
   - Parallel workers run descent and bounded uphill excursions, then combine their layouts.
   - A virtual work clock keeps runs deterministic.
4. **Closure.** Minimum-area endcaps and a local DRC closure pass run last. Every edit goes through the same legality module.

The design does not use negotiated congestion pricing or history costs, and it never does wholesale rip-up and reroute.

- [ARCHITECTURE.md](ARCHITECTURE.md) describes the modules and data flow.
- [CONFIG.md](CONFIG.md) lists every limit and formula.
- [tests/README.md](tests/README.md) describes the verification suite.

## Layout

```
include/brx/   interfaces: tech, occupancy, legality, moves, schedule, io
src/core/      instance loading, board, legality, DEF output, physical audit
src/construct/ pin access, planning, skeleton, twigs, packing, attachment, completion
src/legality/  rule implementations and local DRC closure edits
src/moves/     the 18 refinement moves, one file each
src/refine/    shared refinement helpers, endcaps
src/schedule/  descent, workers, crossover
src/search/    pattern, line, layer-path and shove searches
src/io/        native LEF (tech, cells) and DEF readers, DEF writer
tests/         unit tests and rule probes
```

`M3D/` holds the grid router that brx's construction and refinement moves came from, built for the M3D routing benchmark (vertex-disjoint delay-minimizing trees on a 3D grid). It is standalone and has its own build. See [M3D/README.md](M3D/README.md).
