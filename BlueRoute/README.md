# blue-route

blue-route is a detailed router: it turns a placed DEF into a routed DEF with zero DRC markers. Layers, tracks, vias and pins come from the LEF; the design rules are a calibrated rule set per technology. The supported technology today is ASAP7 (7 nm predictive PDK); see Limits.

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
| OpenROAD (global + detailed route) | 8 | 4,037 s | 1,566 | 0 | 0 | 1,366,393 | 2,636,143 |
| **blue-route** | 16 | **165 s** | **1** | 0 | 0 | 1,373,911 | **2,129,481** |

- **DRC markers** are counted by OpenROAD's `drt::check_drc` over the whole die (tiled, deduplicated). OpenROAD's detailed router reports 0 internally on this run.
- The OpenROAD time is global routing with timing repair (1,023 s) plus detailed routing (3,014 s).
- blue-route's one remaining marker is an M5 corner-spacing case its rule model does not yet cover; the fix is in progress.
- These results were measured with the current development version; the code update in this directory follows.

## Requirements

- Linux on x86-64
- g++ with C++17 and OpenMP
- zlib
- The ASAP7 LEFs, which ship with OpenROAD-flow-scripts in `flow/platforms/asap7/lef/`:
  - `asap7_tech_1x_201209.lef`
  - `asap7sc7p5t_28_R_1x_220121a.lef`

No Python, no OpenROAD, and no pre-converted files are needed at run time.

## Build

```sh
make -j16 brx                                     # builds ./brx
ASAP7_LEF_DIR=/path/to/asap7/lef make test        # unit tests, plus native-reader and CLI tests
```

## Run

```sh
./brx --lef asap7_tech_1x_201209.lef --lef asap7sc7p5t_28_R_1x_220121a.lef \
      --def placed.def --out routed.def --threads 16 --seed 701
```

- `--threads` is 1 to 16, and defaults to 1.
- `--seed` defaults to 701.
- The input is a placed DEF with no signal routing. A net that already has signal routing stops the run with an error naming that net, and nothing is written.
- The reader keeps fixed power routing, special vias, blockages, IO ports and nondefault rules.
- The output keeps everything in the input DEF, and adds the routing of every signal net.
- A run prints the input-read time separately; it is about 1–2.5 s on the designs above.

### Options (environment)

| Variable | Default | Effect |
|---|---|---|
| `BRX_CHAINS` | 3 | Number of refinement chains, each an excursion walk followed by polish. More chains give less wire and fewer vias at roughly linear extra time. |

All other limits are formulas of the design size. [CONFIG.md](CONFIG.md) documents them.

## Checking a result

blue-route is judged with OpenROAD's checker. The checker is not part of this tool.

- `drt::check_drc` on the whole die, tiled so no rule type hits the 10,000-marker cap
- connectivity: opens and shorts
- placement unchanged against the input DEF
- for timing, RC extraction followed by STA

## Current scope and limits

- **One technology so far: ASAP7.** The routing algorithms read the technology from the LEF, but the design-rule set in `src/core/legality.cpp` and `src/legality/` is calibrated against `drt::check_drc` on ASAP7 (line-end and keep-out, spacing, corner spacing, minimum area, cut rules), and the top routing layer is fixed at M7 (`MAXL` in `include/brx/construction_policy.hpp`). A LEF rule it doesn't model stops the run with an error rather than risk an illegal route. Another PDK needs its rule set added and calibrated.
- **Routing layers M2–M7.** M1 is used only for pin access.
- **Up to 16 threads.**
- **No macros or SRAM blocks yet.** Their tests are pending on the ORFS ASAP7 reference designs.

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
