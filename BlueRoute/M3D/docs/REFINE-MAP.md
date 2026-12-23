# What refine/ does, measured on the case-04 record run (seed 310118 → 174,657)

## Where the score comes from

| Stage (virtual time) | Score after | Gain | Main code |
|---|---:|---:|---|
| Construction (to t=11) | 184,063 | — | construct/ |
| Early refinement (t 11→30) | 176,923 | −7,140 | refine moves + transplant |
| Middle (t 30→59) | 176,045 | −878 | refine moves, push, anneal, layer phase |
| Cycles: hot walk + descent + crossover (t 59→119) | 174,945 | −1,100 | schedule/phases.cpp |
| Regional finish | 174,667 | −278 | regional.cpp |
| Chain finish | 174,659 | −8 | chain_finish.cpp |
| Make-room finish | 174,657 | −2 | make_room.cpp |

Almost all the gain is construction plus the first 20 seconds of plain moves.

## The moves (Move interface), one record run

The descent picks one move per attempt (refine/descent.cpp). "Accepted" counts are summed over all 16 workers' private copies.

| Move | File | Accepted | Gross gain | What it does |
|---|---|---:|---:|---|
| rebuild | rebuild.cpp | 4,282 | 27,160 | rip one net, re-route it exactly |
| branch | shove.cpp | 5,447 | 14,084 | re-route one branch, shoving others aside |
| slide | junction.cpp | 2,092 | 11,256 | slide a junction (fork) along the tree |
| transfer | transfer.cpp | 858 | 9,190 | move a sink to a different part of its tree |
| fastExchange | track_exchange.cpp | 240 | 4,836 | two nets swap tracks |
| cut | cut_window.cpp | 692 | 4,472 | jointly re-route the nets crossing one cut |
| relayer | relayer.cpp | 2,374 | 4,318 | change layers of a run, same XY |
| group | group.cpp | 228 | 2,944 | jointly re-route a few conflicting nets |
| vacancy | strip.cpp | 146 | 2,006 | pull a net into an empty track |
| box | box.cpp | 69 | 1,374 | re-route everything inside a small box |
| repack | window.cpp | 515 | 1,038 | repack a local window |
| pair | pair.cpp | 388 | 542 | jointly re-route two nets |
| strip | strip.cpp | 2,260 | 232 | re-route a strip of wires |
| channel | channel.cpp | 33 | 86 | permute 3 tracks across a cut |
| tight, bundle, exchange, cycle | relayer/pair/track_exchange | 0 | 0 | off in the record settings |

Hot walk (phases.cpp) accepted: relayer 968, branch 747, rebuild 457, exchange 314, cycle 45.

## Files that are not moves (engines and phases)

- Phases called by schedule/phases.cpp:
  - transplant (early phase, biggest published gain);
  - push, push_paths, push_wave, push_exchange (push phase);
  - anneal (anneal phase);
  - layer_projection, layer_strip, lift (layer phase);
  - crossover, weave (combining two workers' layouts).
- Finishes: regional, chain_finish, make_room + room_input.
- Helpers: compaction (used by push), witness (off in the record settings: WITNESSES=0).

## Naming problems to fix

- Files don't match their moves: slide lives in junction.cpp, branch in shove.cpp, repack in window.cpp, vacancy in strip.cpp.
- tight, bundle, cycle, witness and the slow exchange never run in the record settings.
- channel and strip run often but gain almost nothing.
