# M3D router

This router builds vertex-disjoint routing trees on a multilayer grid from driver and sink pins. It minimizes the sum of driver-to-sink path delays. A shared trunk contributes to every sink below it. The library contains the deterministic construction and refinement pipeline used by the M3D router. It takes the case as input and builds every candidate from that case.

## Build

Use GCC with C++17 and OpenMP on Linux. From this directory, either build system produces `build/router` and `build/librouting.a`. Use separate build directories when comparing the two builds.

```sh
export M3D_REPO=/path/to/m3d/repo  # checkout of the M3D benchmark repo
cmake -S . -B build -DM3D_REPO="$M3D_REPO"
cmake --build build -j8
```

For a plain Make build, run `make -j8`. Set `BUILD=path` to choose its output directory. The Release defaults use `-O2 -march=native`, OpenMP and disabled floating-point contraction. Build on the machine that will execute the native binary.

## Run

```sh
env THREADS=4 K=2 WORKPCT=15 SEED=1 \
  build/router "$M3D_REPO/benchmarks/case_01.json" /tmp/intro-01.sol.json
```

The first argument names an M3D instance. The second names the destination for its complete JSON submission. Progress, virtual checkpoints and the final total go to stderr. The executable returns zero on success and retains the original 595-second wall safety alarm. Cluster CPU placement and host contention can affect whether a full-work run finishes before the alarm.

## Reproduce 174,667

Start from a shell with router environment variables unset. The recorded profiles are whitespace-separated environment assignments.

```sh
(
  set -a
  . ./profiles/congested-04.cfg
  set +a
  SEED=310118 build/router "$M3D_REPO/benchmarks_congested/case_04.json" /tmp/case-04.sol.json
)
sha256sum /tmp/case-04.sol.json
(cd "$M3D_REPO" && python3 -m m3d.cli evaluate \
  --case benchmarks_congested/case_04.json --sol /tmp/case-04.sol.json --suite benchmarks_congested)
```

The expected SHA-256 is `fe1b7a238b3b445fc02c121e0993f7bdcc373cfc9d435cf62fea25fb0d209d85`. The official checker reports `legal=True total_delay=174667`. The profile requests 16 specific CPU IDs. On a host with different CPU numbering use an available OpenMP place list, for example `OMP_PLACES=cores`, while preserving the worker count and all routing settings.

## Configuration and embedding

The executable and library read the typed router options once at process startup. `SEED` accepts an unsigned decimal 64-bit value, `THREADS` sets the worker count, and `WORKPCT` scales deterministic work. Some inherited settings have phase-specific defaults. The generated reference also identifies inactive assignments retained in the recorded profiles. [Configuration reference](CONFIG.md)

CMake consumers can use `add_subdirectory(routing-explore)` and link the `routing` target. Include `routing/parallel/route.hpp`, read a `routing::Case` from a stream, and call `routing::solve(instance, solution)`. A successful call fills `solution.trees` and `solution.score`. The application can consume the trees directly or use `routing/core/io.hpp` to write the submission. Multiple calls in one process start fresh, and concurrent calls serialize around the active search grid. The CLI owns the wall alarm.

## Verification

```sh
M3D_REPO="$M3D_REPO" make smoke
M3D_REPO="$M3D_REPO" make delays
M3D_REPO="$M3D_REPO" make replay
M3D_REPO="$M3D_REPO" make golden
```

With a CMake build configured with `M3D_REPO`, run `ctest --test-dir build -LE long --output-on-failure` for the short tests, or `ctest --test-dir build -L long --output-on-failure` for the full panel. The tests regenerate layouts under a temporary directory, check the complete file hashes and invoke the official evaluator. The delay test compares every net's physical score and checks a shared-trunk tree under two asymmetric cost profiles. The replay test routes three different grid sizes and then returns to the first case inside one process.

To check a saved router layout or run a single golden row, use the script directly.

```sh
python3 tests/golden.py delays --saved "$M3D_REPO/benchmarks_congested/case_04.json" /tmp/case-04.sol.json
python3 tests/golden.py golden --suite benchmarks_congested --case 04 --seed 310118
```

Use `--places` to override OpenMP CPU placement for a replay. The full profiles take several minutes per congested case. All tests use the external M3D repository for the inputs and official checker. [Golden manifest](tests/golden.tsv) · [Architecture and extension interfaces](ARCHITECTURE.md)

## Results

Best legal layouts we reached on the congested M3D cases, scored by the official checker (`python3 -m m3d.cli evaluate`). Lower is better.

| Case | Ours | Leader | Gap |
|---|---:|---:|---:|
| congested 01 | 52,169 | 52,233 | -0.12% |
| congested 02 | 93,364 | 92,856 | +0.55% |
| congested 03 | 159,479 | 159,095 | +0.24% |
| congested 04 | 172,469 | 172,047 | +0.25% |

Each record comes from one construction run followed by chained refinement passes, keeping the best of several seeds per pass. Construction quality decides most of the final score, so the case 01 profile (more construction work) is the better starting point for the other cases. The single-run reproduction above (174,667 on case 04) is the checked-in golden test, not the record.
