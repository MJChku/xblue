# Architecture

## Routing a case

`readCase` translates input pin coordinates into flat vertex IDs and builds fixed adjacency, pin ownership and physical delay tables. `solve(const Case&, Solution&)` acquires a routing session, initializes per-case search tables and starts the worker team. Only immutable trees cross a worker handoff. The caller receives the verified forest after the last regional pass.

```text
Case and Config
  -> geometry, demand, lower bounds and topology plans
  -> pilots and ranked scaffolds
  -> complete and verify candidate parents
  -> private worker layouts and ordered family exchanges
  -> descent, excursions, landings and continuation
  -> disjoint regional patches and exact verification
  -> Solution -> JSON or application consumer
```

| Layer | Interface and responsibility |
| --- | --- |
| `core` | `Case`, `Net`, parent-first `Tree`, `Solution`, physical scoring, JSON and grid indices. `Layout` maintains occupied vertices, parents, depth, children and downstream sink counts as immutable trees change. |
| `search` | `Search` and `PackedWave` implement ordered shortest-path queues. `attach.cpp` implements single-net attachment through worker-owned scratch. Cut/closure primitives and small-slice shortest paths support constrained searches. |
| `construct` | Net topology planning, embedding and twig packing feed a `SkeletonBuilder`. Direct and ranked `Constructor` implementations determine which scaffold and donors a worker completes. A staged candidate may require a final attachment pass. |
| `refine` | Move families, worker-journal transactions, whole-forest trials, and acceptance policies. Separate files own shoves, junction slides, group and pair searches, track exchange, layer projections, transplants, corridor compaction, crossover repair and regional finishing. |
| `schedule` | The worker-local `WorkClock`, rate table, input-size scaling, phase boundaries, seed handoffs and trace events. The coordinator advances each logical worker to the next prescribed virtual boundary. |
| `parallel` | `RoutingSession`, worker contexts, leases, incumbent verification, family snapshots, ordered exchanges and the top-level solve. The worker owns its RNG, layout, edit journal, reusable wavefronts and donor archive. |
| `config` | `options.def` declares each router environment key, type, default and meaning. It supplies both the typed fields and the loader, and generates CONFIG.md. |
| `app` | Two positional arguments, instance input, wall alarm, solve and serialized output. |

## Geometry and scoring

Vertex ID is `x + width*y + planeSize*z`. The six neighbor slots have fixed order. For a legal edge `Case::edgeDelay` uses the layer cost for a planar step and the via cost for a vertical step. Each immutable tree begins with `(driver, -1)` followed by `(child, parent)` pairs in traversal order. That order supplies root depths in a single pass. `treeDelay` sums the depths at sink vertices. The full board score is the sum of the individual tree scores. Footprint and construction penalties guide proposals separately from the physical objective.

`Layout::put` builds occupancy and depth in forward order and counts descendant sinks in reverse order. `Layout::remove` releases a net's occupancy. The incremental verifier checks changed trees in its own owner and distance arrays. It checks the root, legal edges, pins, exclusive ownership and every stored score before recording an incumbent. The Python M3D checker independently reconstructs trees from the saved JSON.

## Finding a move family

| Family | Source under `src/` | Entry point or transaction |
| --- | --- | --- |
| Branches, junctions and forks | `refine/shove.cpp`, `refine/junction.cpp`, `construct/attachment.cpp` | `Worker::branch`, `Worker::slide`, `SkeletonBuilder::moveFork` |
| Track displacement, layer lifts and strip permutations | `refine/push.cpp`, `refine/push_paths.cpp`, `refine/lift.cpp`, `refine/layer_strip.cpp` | `DirectedPush::attempt`, predicted displacement checked by `commit` |
| Imports and transfers | `refine/transplant.cpp`, `refine/transfer.cpp` | `Transplant::fit`, `Transplant::trade`, `Worker::transfer` |
| Net relayer and fixed projection | `refine/relayer.cpp`, `refine/layer_projection.cpp` | `Worker::relayer`, `FixedProjection::install` |
| Corridor compaction | `refine/compaction.cpp` | `CorridorCompactor::step`, fresh-branch pulls during construction |
| Group reroutes and exchanges | `refine/group.cpp`, `refine/pair.cpp`, `refine/track_exchange.cpp`, `refine/push_exchange.cpp` | `Worker::solveGroup`, `pairSearch`, `cycleRoute`, `DirectedPush::exchange` |
| Box, channel and cut-window edits | `refine/box.cpp`, `refine/channel.cpp`, `refine/cut_window.cpp` | `Worker::solveBox`, `channel`, `cutWindow` |
| Weaving, crossover and landing | `refine/weave.cpp`, `refine/crossover.cpp`, `parallel/exchange.cpp`, `schedule/phases.cpp` | `weave`, `pathChild`, `Exchange::share` |
| Regional finish | `refine/regional.cpp` | `region::sweep`, window proposals and indexed patch merge |

## Add a move

For a worker-local net move, implement the family in `src/refine/` and expose a `const Move` in `routing/refine/move.hpp`. Its proposal receives a `Worker&` and a `MoveTarget`. Save every affected net before changing it. Stage edits with the existing worker operations. Return true with the journal open on success. On a failed proposal, leave the board in the state required by the caller.

`Move::propose` records the original board total and returns a `MoveTrial`. A negative `delta()` means the board improved. The caller can inspect the staged trees, verify or publish them, then `apply()` to finish the journal or `reject()` to restore it. Add the selection at the appropriate policy boundary in `descent.cpp` or `schedule/phases.cpp`. Preserve the ordering of existing random draws and draw move-specific arguments only after selection. There is one dispatch per proposal. Queue pops and relaxations remain direct or inline calls.

Stateful families also expose their own proposal geometry. Directed pushes compare a predicted delta with the actual worker transaction. Layer projection installs a proposed set of layer coordinates and verifies its cost. Transplants check the complete result before publishing. Compaction retains its existing temperature-dependent acceptance. These families use the same worker journal at the install boundary. Crossover repairs and the regional merge can finish several inner journals, so `ForestTrial` holds their immutable starting trees. It checks the whole-board delta and uses the caller's existing restore operation. A full reconstruction and a differential restore charge different amounts of virtual work.

## Add a constructor

Implement `Constructor::complete(SkeletonBuilder&, Worker&, CompletionRequest&)` and register the strategy at the worker selection in `parallel/route.cpp`. The request supplies the logical worker and attempt, mode, deadline, stable-ranked scaffold list and optional common pilot. Return a candidate in `builder.a`, and use `builder.stagedFinish` when the worker must finish its remaining sinks. Verification, opening refinement and family publication stay in the common coordinator.

The direct strategy replays the common pilot when available. The ranked strategy selects a scaffold and compatible donors using the original ordering and can change the completion mode. The pilot and scaffold pool are generated from the case before the barrier. Each strategy is invoked once per completion attempt.

## Ownership and determinism

- The active session serializes full solves in one process. Geometry and prepared lookup tables retain a fixed address during a solve. The session owns shared counters, worker-indexed result slots and trace buffers. Legacy kernels reach those via module-local bindings. A second solve replaces the case tables and starts fresh worker search and verification state. The case model, immutable result and standalone delay routine have no dependency on a live session.
- Keep seed arithmetic, integer widths, queue insertion order, neighbor rotation, stable sorts, scoring ties and parent-first serialization order. Preserve the sequence of random draws, including arguments GCC evaluates within a single call. A change can keep the total while producing a different layout.
- `seconds()` charges work. Extra deadline checks, omitted calls, changing their short-circuit order, or charging full-board work for a small edit can move a worker to a different phase. Wall time serves only as the CLI safety stop. The trace observes the virtual clock.
- Keep the existing fixed-order exponential, logarithm and power routines, compiler floating-point behavior and operation order. Build each translation unit with contraction disabled. The golden manifest tests the GCC build and its standard library.
- Each exchange row has one writer. Barriers delimit collection and publication. Reductions inspect logical worker IDs and families in a fixed order. Regional tiles can execute in dynamic order because each writes its indexed patch against a frozen board. Merge patches in tile order.
- Test a small intro replay after any structural change, then run the complete golden matrix. The 16-thread congested profiles exercise shared pilots, paired branches, crossover, excursions and regional merging. Intro replays also exercise default configuration values.

## Boundaries retained from the routing engine

The router consumes the M3D instance representation and retains its six-layer-oriented search strategies, dense net indexing and ceiling of sixteen logical workers. The worker declaration groups scratch fields used by several cooperating move families. Replacing a tree can affect the next search's journal, counters or RNG stream, so these families share one worker object across translation units. The full-solve process lock protects legacy fixed-address geometry and session bindings. These interfaces let an embedding application reuse case data, exact scoring and resulting trees independently of the full schedule.
