# Verification

Set `ASAP7_LEF_DIR` to the ASAP7 LEF directory (for example `OpenROAD-flow-scripts/flow/platforms/asap7/lef`). Tests that run OpenROAD read its path from `OPENROAD`; tests that use KLayout need `klayout` on the path. A test whose tool is missing prints `SKIP` instead of failing.

## `make test`

- Rule boundaries, terminal access, topology, overlay isolation, minimum-area extension, and a three-net cycle in which every single-net move fails on its own.
- `test-readers`: LEF polygon decomposition, all eight DEF orientations, escaped names, nondefault rules, port transforms, both forms of DEF via, wildcard power paths, end extensions, fixed cut exclusions and routing blockages. A CLI test checks that the output keeps the input bytes and that a rejected input leaves an existing output intact.
- `test-window`: the via bounding-box boundary, pad unions, and a corner-spacing case at a checker tile edge.
- `test-bridge`: a trapped M4 landing between two fixed conductor ends.
- `test-reconnect-end`: a four-terminal subtree with an illegal end, repaired while both branches keep their anchors.
- `test-access-drc`: eleven small placed DEFs routed and measured with OpenROAD's `drt::check_drc`.
- `test-macro-lead-gap`: a crop of `leon3_vta_noc` where a macro pin's lead and a routed wire of the same net sit 11 nm apart on one M4 track; they must be joined, with 0 DRC markers.
- `test-v5-macro`: a crop of `riscv32i` with a route from an SRAM macro pin up to M6. Every V5 must pass the stock KLayout deck's `V5.M6.AUX.2` rule.

## Other targets

- `make test-rules` builds miniature DEFs, runs OpenROAD, and checks the intrinsic-rule outcomes that the rule model is calibrated against, including a tiled-window seam.
- `make test-flow` enumerates standard-cell access across the R, L and SL libraries and routes small macro-orientation placements.
- `make test-deck` checks KLayout rule boundaries on generated probes.

`tools/crop_def.py IN.def OUT.def X0 Y0 X1 Y1 [--nets a,b]` cuts a window out of a routed or placed DEF, to make a small reproducer.
