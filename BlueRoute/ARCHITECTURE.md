# BRX • XBlue-C routing on ASAP7

BRX reads ASAP7 technology LEF, cell LEF and placed DEF, then performs planning, pin access, detailed routing, refinement and closure in one C++ process.

## Native input and output

| Responsibility | Implementation |
|---|---|
| File and token reading | [reader.cpp](src/io/reader.cpp) reads the original bytes and tracks token offsets and line numbers. Escaped identifiers and quoted property values are consumed as single tokens. |
| Technology and master geometry | [LEF reader](src/io/lef_reader.cpp), [layers and vias](src/io/lef_tech.cpp), [masters](src/io/lef_cells.cpp). The reader validates routed layers, intrinsic rule clauses and the named via enclosures against the calibrated ASAP7 technology, then retains each master’s pins and obstructions. |
| Placement and connectivity | [DEF reader](src/io/def_reader.cpp), [IO ports](src/io/def_ports.cpp), [NDRs](src/io/def_ndr.cpp). The typed design preserves terminal order and the byte offset of every signal net terminator. |
| Fixed geometry | [Special nets](src/io/def_special.cpp), [via definitions](src/io/def_vias.cpp), [obstructions and fills](src/io/def_blockages.cpp). Rectilinear polygons are decomposed into rectangles. PG paths and via arrays become fixed metal and cut shapes. |
| Board initialization | [Placement binding](src/io/load.cpp) resolves terminal ownership and applies each placement [transform](src/io/geometry.cpp). [Access enumeration](src/io/pin_access.cpp) tests VIA12 enclosure against the union of M1 pin shapes and finds M3 columns on eligible M2 landings. [Board input](src/io/board_input.cpp) installs preferred tracks, fixed metal and cut exclusions before pin reservation. |
| Output | [DEF writer](src/io/def_writer.cpp) copies slices of the original DEF and inserts the emitted wires and vias at parsed signal terminators. It merges close same-net wire intervals and omits synthetic VIA12 tags on direct M2 contacts. The writer renames a completed temporary file into place. |

## Data and ownership

- [Technology](include/brx/tech.hpp) uses the actual per-layer DEF tracks. The constructor retains shove7’s transposed axes and eight internal units per nm. An occupied interval extends from each wire end by the largest landing-pad half-length on the layer. Individual cut and metal dimensions are in [rules.hpp](include/brx/rules.hpp).
- [Occupancy](include/brx/occupancy.hpp) indexes intervals by track and axial bin, ordinary cuts by two-dimensional bucket, and fixed via/blockage cut exclusions by track. These survive publication and board reconstruction. Imported obstructions and owned pin landings are recorded before temporary access reservations and clock halos.
- [Physical verification](src/core/verify.cpp) reconstructs the emitted wire rectangles and both actual LEF metal enclosures of each via. A union-find connects intersecting shapes and groups all shapes of a terminal. A layer-wise sweep checks for contact between distinct signal nets. Both checks run after construction and again before writing the result. The external checker additionally evaluates design-rule markers.

## From placement to the first connected layout

The PA2 reservations, static global planner, track embedding and bounded bidirectional line search derive from the supplied shove7/XBC constructor. The M3D input is a model for the construction stages, neighborhoods and work schedule. Its lattice, delay cost and layout representation do not describe ASAP7.

1. [Pin access](src/construct/pin_access.cpp) visits the least flexible terminals first. A candidate reserves an M2 stub and an M3 landing together when possible. An M2 cell pin can supply the lower landing itself. A pin with no conflict-free access fails construction.
2. [Planning](src/construct/planning.cpp) grows an MST of coarse pin cells. Straight, L and Z patterns compete using committed demand and the bounding-box forecast of unplanned nets. Each net is planned once.
3. [Skeleton growth](src/construct/skeleton.cpp) orders attachments around the driver, placed IO, or first terminal. Signal trees use a path-length term for higher fanout. Clock and enable nets get early access and coupling reservations.
4. [Twig selection](src/construct/twigs.cpp) chooses an unfinished terminal, its closest tree contact and a routing window. [Packing](src/construct/packing.cpp) uses colored, guarded tiles for local nets. Larger nets offer one twig at a time. A deterministic greedy packing selects disjoint enlarged windows for an OpenMP round.
5. [Attachment](src/construct/attachment.cpp) embeds a layer sequence on reachable tracks, tries bounded jogs, and commits the branch and its terminal contacts. [Completion](src/construct/completion.cpp) spends counted search work on the remaining terminals. It can stretch perpendiculars, shove a bounded chain of blockers or open a local corridor. Completed nets remain in place. Area and line-end extensions precede the construction audit.

The constructor's first pin-access and routing passes prefer staggered line ends. Its fallback can leave spacing or area markers. Construction success requires a connected layout with isolated signal nets. The marker counts in REPORT.md include all residual violations.

## Private proposals and publication

[Tree](include/brx/refinement.hpp) owns the runs, cuts and selected pins of a net. Workers start from an immutable board. A private layout stores only the nets it has changed. Within a joint proposal the candidate tree overrides the worker tree, which overrides the published tree. The [board](src/core/board.cpp) indexes full via landing envelopes, fixed obstacles and clock halos. Fixed objects have a separate owner encoding, so moving a net cannot inadvertently hide its fixed obstacles from another net.

All 18 operators use [Move::attempt](include/brx/moves.hpp). The shared [legality module](src/core/legality.cpp) applies these checks to the **whole** proposed set.

| Rule | Transaction check |
|---|---|
| R1 | Merge short same-net gaps, account for owned fixed pin shapes, reject foreign polygons inside the layer's same-track spacing. |
| R2 | Query the two actual one-pitch neighbors. Positive overlap is permitted. An end facing another within the stagger distance can extend one nm past it. The wider M2 rail gap is exempt. |
| R3 | Try every integer-nm split of the missing area between the two ends. Revisit the whole joint patch until no interval changes. Reject a patch that fails to converge within the pass limit. |
| R4 | Check rectangular cut separation against fixed cuts, the frozen board, all private cuts and the other cuts on the candidate net. Distinct-net coincident cuts also fail. |
| R5 and access | Default-width rectangles, preferred tracks, adjacent-layer LEF vias and enumerated cell accesses constrain enclosure and shape. The candidate must join every terminal and every retained conductor. |
| R6 | Construction reads the DEF NDR attributes. Cost optimization preserves clock, enable and NDR trees and indexes their halos separately from fixed metal. DRC closure can edit a protected net to repair a violation. |

The fit uses the maximum pad on each layer as a conservative metal envelope. The physical verifier uses the dimensions of each specific via. Checker measurements determine the benchmark result.

## Move neighborhoods

| Move | Candidate geometry |
|---|---|
| [rebuild](src/moves/rebuild.cpp) | Enumerate two-pin accesses and direct or one-bridge paths. For a general tree, grow new attachments from a selected root or a median spine. |
| [branch](src/moves/branch.cpp) | Shift one branch toward its contact median. Displace obstructing runs to the next track in the same transaction. |
| [slide](src/moves/slide.cpp) | Move a junction trunk toward the median of its perpendiculars' remaining contact intervals and stretch those perpendiculars. |
| [transfer](src/moves/transfer.cpp) | Peel a terminal path to the first fork and attach its sink to the remaining tree, possibly using an alternate access. |
| [fastExchange](src/moves/fastExchange.cpp) | Try one swap with an overlapping run on an immediately adjacent track. |
| [exchange](src/moves/exchange.cpp) | Evaluate the joint fitted cost of swaps in a wider track neighborhood. |
| [cut](src/moves/cut.cpp) | Jointly assign crossing runs at a transverse cut to the tracks already occupied there. |
| [relayer](src/moves/relayer.cpp) | Move a run to a parallel routing layer. Recompute the crossing track and the adjacent-layer vias for its incident perpendiculars. |
| [group](src/moves/group.cpp) | Follow the blockers of a preferred shift and push a chain into a vacant track. |
| [vacancy](src/moves/vacancy.cpp) | Pull a run into an empty parallel interval in its preferred direction. |
| [box](src/moves/box.cpp) | Optimize fully enclosed trunks on a selected layer inside a bounded box. Preserve external contact sites. |
| [repack](src/moves/repack.cpp) | Enumerate track assignments inside a short window including vacant tracks. |
| [pair](src/moves/pair.cpp) | Reattach a terminal on each of two neighboring trees and accept their combined geometry and cost. |
| [strip](src/moves/strip.cpp) | Compact runs in a longer strip while preserving their transverse order. |
| [channel](src/moves/channel.cpp) | Rotate three consecutive occupied tracks across a cut. |
| [tight](src/moves/tight.cpp) | Build a sparse contact graph, add local shortcuts, select a spanning forest and peel nonterminal leaves. Trim unused metal back to the retained contacts. |
| [bundle](src/moves/bundle.cpp) | Translate an overlapping, order-preserving bundle of runs by a common track offset. |
| [cycle](src/moves/cycle.cpp) | Follow occupied preferred tracks and rotate a closed dependency chain. A regression fixture requires three nets to move atomically. |

[Run editing](src/refine/run_edit.cpp), [pin attachment](src/refine/pin_path.cpp), [contact graph simplification](src/refine/shortcut.cpp) and [track assignment](src/refine/track_assignment.cpp) are shared geometric operations. The operators search bounded neighborhoods. Publication checks legality even for a candidate obtained from an exhaustive local assignment.

## Schedule and determinism

[Descent](src/schedule/descent.cpp) shuffles eligible nets with the seed, then visits a size-dependent number of logical workers. A [worker](src/schedule/worker.cpp) owns its proposal history and copies only touched nets. Its hot phase can spend bounded debt against its best prefix. Cooling and chained polish try to repay that debt. Only improved prefixes reach publication.

At each batch boundary, [crossover](src/schedule/crossover.cpp) takes compatible whole patches from sibling layouts in logical worker order. A stale owner invalidates the patch. Otherwise the joint geometry is fitted and checked against the current board again, and the expected cost change must still hold. This preserves dependencies between beneficiaries and displaced nets. After the last polish, [endcap repair](src/refine/endcaps.cpp) revisits eligible trees with a remaining modeled area or spacing defect.

The virtual clock advances by visits and local search expansions. OpenMP changes how many workers execute concurrently. The shuffle, neighborhoods, batch boundaries and publication order are independent of elapsed time. The tests under `tests/` cover rule boundaries, worker visibility, rollback and a three-owner rotation. REPORT.md records full DEF replays.

## Checker-calibrated rules and final closure

The [rule files](include/brx/asap7) encode minimum width and area, parallel spacing, end-to-end separation, EOL keepouts, convex corners, cut spacing and via enclosures. [The metal fitter](src/legality/polygon_fit.cpp) tests the complete proposed interval against all layers of occupancy. [Cut checking](src/legality/cut_spacing.cpp) uses the real rectangular cut dimensions. Both PA and refinement feed these rules. [Checker probes](tests/rules/run.py) test threshold equality and both sides of each boundary.

TritonRoute selects a via for a worker using the bounding box of both metal enclosures. It selects a wire using the wire’s own bounding box. The [worker view](src/legality/worker_window.cpp) projects these objects separately before merging same-net pads. It checks exposed pad gaps and corners against the inward neighboring track. A VIA56 pad can expose a 46 nm longitudinal edge on M6, below the 50 nm EOL threshold. In that case the keepout can reach the inward neighboring track even when the complete wire passes the ordinary stagger check.

[Pin access](src/construct/pin_access.cpp) uses the calibrated VIA12 rule to reject partial M1 shapes that fail DRT. It fits both M2 and M3 at every reserved escape. Fixed pins and artificial clock reservations have separate owner tags. Local monotone extensions preserve terminal connectivity, and topology-changing patches additionally check the emitted shapes and fixed terminals by union-find.

[Closure](src/legality/local_closure.cpp) revisits individual violations after polish. It can extend a run, prune a redundant cut, shift an access or junction, or replace one crossing with a three-cut jog on the same two layers. A [joint shove](src/legality/local_shove.cpp) can displace a blocking trunk and extend the beneficiary in the same patch. A [bridge edit](src/legality/local_bridge.cpp) can stagger a short landing and its adjacent trunks together. The shover retracts a vacated endpoint to its surviving contacts. A trapped endpoint can retract into its own wire and reconnect through [a two-cut bridge](src/legality/end_jog.cpp) on either side of the adjacent layer. The local gate compares new and pre-existing witnesses before publication. If any modeled witness survives the closure sweeps the router exits with an error. The writer atomically publishes the completed DEF after the final connectivity and short audit. The independent checker and extracted three-corner STA run from [the acceptance harness](tools/accept.sh).
