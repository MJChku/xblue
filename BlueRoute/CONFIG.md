# Running BRX

Build from this directory with GNU C++17, OpenMP and Make.

```sh
make -j12
./brx --lef $ASAP7_LEF_DIR/asap7_tech_1x_201209.lef \
      --lef $ASAP7_LEF_DIR/asap7sc7p5t_28_R_1x_220121a.lef \
      --def ../../instances/L3S0/pre_route.def \
      --out runs/example.def --threads 16 --seed 701
```

| Option | Meaning |
|---|---|
| `--lef FILE` | Repeat for the ASAP7 1× technology and cell libraries. Supply every referenced master and the calibrated named vias. |
| `--def FILE` | Placed, uncompressed DEF in 1,000 DBU/µm with a rectangular die at the origin and preferred tracks for M2–M7. |
| `--out FILE` | Routed DEF. Its parent directory must exist. The binary replaces the destination atomically after both geometry audits. |
| `--threads N` | OpenMP worker count, 1–16 inclusive. Defaults to 1. |
| `--seed S` | Unsigned 32-bit seed for refinement. Defaults to 701. |
| `--help` | Print the command syntax. |

Environment: `BRX_CHAINS` (default 3) sets the number of refinement chains (excursion walk + polish). More chains trade time for wire and vias; 3 reproduces the signed-off results.

The binary opens the specified LEFs and DEF directly. The `[input]` line on stderr measures reading, validation, placement transforms, access enumeration and fixed-board initialization. Router wall time also includes pin-access reservation, routing, audits, refinement and DEF output. Standalone routing has no Python, OpenROAD, guide or JSON dependency.

### Supported inputs

BRX supports rectilinear LEF pins and obstructions, all eight DEF placement orientations, IO ports with separate placement transforms, multiple track patterns, and standard CTS nondefault rules. Unsupported rule changes on a routed layer fail during technology validation. Default-width signal NDRs can request soft spacing up to twice the layer width. Other NDR definitions can be preserved for fixed geometry. Applying a hard-spacing, width-changing, custom-via or minimum-cut rule to a signal reports its name and the affected net.

Placed components retain their positions. Special nets retain their fixed metal, including Manhattan wires, explicit end extensions, wildcards, rectangles, rectilinear polygons and oriented via arrays. Named LEF vias, rectangular DEF vias and DEF vias generated from cut size, spacing, array dimensions, enclosures, origins and offsets are expanded for occupancy. Routing blockages and metal fills reserve routing space. Placement blockages, groups, regions, comments and net properties pass through to the output. Wide fixed metal and spacing overrides reserve conservative clearance.

BRX routes from placement. Any existing ROUTED, FIXED or COVER signal path produces a diagnostic naming the net before the output is opened. Other unsupported input, such as diagonal geometry, a nonzero LEF macro origin, an asymmetric GCell grid or a terminal without a legal access, also stops the run. With no explicit GCell grid, the checker-calibrated window model uses 570 nm.

### Verification

`make test` includes reader geometry and standalone CLI tests. `make test-rules` runs the external checker calibration. The benchmark harness `tools/run.sh` takes a lane-wide job slot, runs BRX and invokes the external checker with `DRC_TILES=4` and 16 checker threads. It records commands, hashes, wall time, move logs and checker JSON. Checking and timing sign-off are separate from the routing command.

For the acceptance run, use `tools/accept.sh INSTANCE NEW_TAG`. The first JSON is `runs/INSTANCE_TAG/check.json`. After a clean check the harness runs the original benchmark checker with `--signoff` on the same DEF and saves `signoff.json`. Success requires a clean report in each of 16 tiles and successful tt/ss/ff results with zero lost pins. Timing is evaluated with the benchmark RC extraction and STA settings.

## Work clock and objective

| Policy | Value and units |
|---|---|
| Descent objective | Centerline length in nm plus 80 nm per emitted via. Each move logs the two signed components separately. |
| Eligible nets | Connected signal trees with 2–160 terminals. Clock, enable, NDR and direct M2 cell-pin trees are excluded from cost optimization. DRC closure can make a local edit on an affected tree. |
| Construction completion | Four possible serial passes. With S design sinks and O open nets, the first per-net work allowance is max(5,000, 32S/O). Later passes allow 32S times the pass index. A search expansion or shove probe advances the deterministic counter. |
| Refinement work | For N eligible nets and S eligible sinks, N rebuild starts and N contact-graph simplifications, followed by three chains. Each chain contains ceil(S/8) six-attempt excursions and N three-attempt polish visits. |
| Worker population | 128 logical children per snapshot, except the last partial batch. OpenMP uses the requested physical thread count. |
| Debt | During the first three excursion steps, allow at most clamp(starting net score / 32, 80, 480) nm-equivalent debt below the best prefix. The last three steps use descent. |
| Polish | Every third first step rebuilds, the others transfer. Each then tries a slide and tightens the contact graph. |
| Legality | At most eight monotone fitting rounds per proposal. The pin and track rules are integer quantities derived from the ASAP7 technology, listed in [rules.hpp](include/brx/rules.hpp). |
| Final endcaps | One deterministic sweep over eligible nets. A spacing or minimum-area repair can add metal and is accounted separately. |

## Construction policy

The compiled constants in [construction_policy.hpp](include/brx/construction_policy.hpp) apply to every instance. Distance quantities below are in internal units of 1/8 nm, except where indicated. These constants define local search families and their expansion bounds.

| Parameters | Meaning |
|---|---|
| MAXL, maxSegs, capOverride | M7 is the highest layer. Enumerate up to 7 layer segments, or 11 for clocks. Keep at most 12 candidate tracks at an embedding step. |
| pld1, pld2, pld3, layW, viaW, lowPen | Rank layer plans by distance bands at 6,000, 40,000 and 160,000. Layer deviation weighs 1, a cut weighs 2, and there is zero extra lower-layer penalty for signals. |
| m2Direct | Direct one-segment M2 pattern limit of 1,200. M2 otherwise serves as the access layer. The refinement two-pin family can also use a longer legal direct connection. |
| pdA, pdMin, pdL | Driver-rooted trees with at least 4 terminals add 0.3 times driver path length and a lower-layer attachment penalty of 6,000 or 2,000. |
| detF, detAdd, lsDetF, lsDetAdd | Prefer connections within 1.5 times contact distance plus 20,000. Keep a longer line-search path as a fallback. |
| clkShort, clkMid, clkVia, clkLayW | Clock plan distance thresholds are 12,000 and 300,000. Clock plan via weight is 4 and layer-deviation weight is 8. |
| clkDetour, clkMaxVia | Clock pattern guard permits 130% of distance plus 4,000, with at most 10 cuts. |
| haloMinL, ndrMinL | Coupling reservations start at M5 for critical nets and M4 for NDR nets. Net class follows clock/enable terminal semantics, CTS naming conventions and DEF NDR attributes. |
| netMargin, connMargin | Both the net and individual connection windows grow by 8,000. Guarded square tiles use sides of 2¹⁷ and 2¹⁸, with half-tile offsets and four colors. |
| budget2, patBudget, probeBudget | Wider pattern embedding gets 3,000 nodes per search. Total pattern and probe work limits per connection are 600 and 20,000. |
| probeExp, finishRem | Ordinary probes expand up to 60 frames, with a finish-pattern attempt inside 20,000. |
| repWin, repExp, repTg, repBeam | Repair window 120,000, expansion bound 400, up to 10 targets and beam width 4. |
| shoveDepth, cbStep, cbDepth | Three levels of shove, with a cage-break radius of 8 tracks and one additional level during a cage break. |
| lsWin, lsLev, lsCap, lsEsc, lsBreak, lsBreakLen | Line-search window 200,000, at most 40 levels, a 100-line wave limit and 40 escape tracks. Permit two levels of cage breaking and a 600-unit search extension beyond a blocked end. |
| probeShoveMax, probeShoveLen, hopTr, hopK | A probe can try up to 30 shoves of length up to 8,000. Two-hop completion samples nearby tracks with radius 3 and tries up to 8 candidate waypoints. |
| WDESC, HOPDA | Pin escape searches clear 700 units beyond the landing pad on one side and two-hop waypoint probes are offset in 1,500-unit increments. |
| Global plan | 8,000-unit coarse cells, two cells of pattern detour, 0.5 capacity derating and a forecast multiplier of 1.0. |
| PA2 | Process terminals by access count. Search two, four and eight M3 pitches for a legal escape. Fit an integer-grid M2 stub and M3 landing to the minimum polygon length and line-end rules before reserving them. Reserve up to 3,000 units of escape along an IO track. |

## Refinement neighborhoods

Local constants limit enumeration costs. Rebuild and transfer test the nearest five conductors, at most eight layer sequences per target and 40 embedding nodes per sequence. A median spine tests three parallel layers and up to 24 offsets. A slide can step back six tracks from the preferred median. Vacancy probes up to four tracks. Fast exchange looks one track away and scored exchange looks four. A group push follows at most five runs. A cycle follows at most six and a bundle moves at most four. Channel rotates exactly three adjacent tracks. Regional assignment accepts up to four runs and five slots. The box extends six pitches along the seed run and two tracks across it. Tight uses an eight-pitch shortcut radius, doubled during hot steps.

## Sign-off geometry

The worker pitch is seven GCells. BRX reads the GCell pitch and the largest nondefault spacing from the placed DEF. The benchmark supplies a 570 nm GCell pitch when the DEF omits its grid. The worker halo is the greater of the checker’s 2,000 nm minimum and the largest nondefault spacing. These are checker geometry parameters.

`tools/calibrate_pin_access.py` regenerates the M1 rule table by probing relative LEF rectangles, oriented pin accesses, both sides of a worker and each integer offset at which a VIA12 may be visible without its enclosing M1 strip. The table is keyed by geometry. The standard VIA definitions and input placement are preserved.

Local closure examines a four-pitch neighborhood. A junction shift can visit eight tracks. A same-layer jog explores up to four tracks on each axis. A coupled shove moves a local blocker by up to four tracks. A two-cut bridge can slide eight tracks and move an incident trunk four tracks. When ordinary shoves fail, the local fitter can cross a synthetic clock reservation while checking all physical metal, cuts and the final extracted timing. An endpoint jog tests up to six tracks inward and a bridge up to eight tracks away on either adjacent layer. The order is deterministic. A pass with no accepted edit stops the search. Remaining witnesses stop DEF publication. Unresolved modeled witnesses are printed with net name, layer, track and along-track coordinate in nm. The benchmark decides acceptance.
