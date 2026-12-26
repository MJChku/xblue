CXX ?= g++
CXXFLAGS ?= -O3 -g0
CPPFLAGS += -Iinclude
export TMPDIR := $(CURDIR)/build/tmp
sources := $(wildcard src/*.cpp src/*/*.cpp)
objects := $(patsubst src/%.cpp,build/%.o,$(sources))

brx: $(objects)
	$(CXX) -fopenmp $^ -o $@.pending
	mv $@.pending $@

build/%.o: src/%.cpp
	@mkdir -p $(@D) $(TMPDIR)
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp -MMD -MP -c $< -o $@

-include $(objects:.o=.d)

# Unit tests load the ASAP7 technology LEF (tests/technology.hpp).
tech_objects := build/io/geometry.o build/io/lef_reader.o build/io/lef_tech.o build/io/lef_cells.o build/io/reader.o build/io/technology.o

.PHONY: test
test: build/test_legality
	./build/test_legality

build/test_legality: tests/legality.cpp $(tech_objects) build/core/legality.o build/legality/polygon_fit.o build/legality/cut_spacing.o build/core/tree.o build/core/board.o build/legality/worker_window.o
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $^ -o $@

test: test-cycle
.PHONY: test-cycle
test-cycle: build/test_cycle
	./build/test_cycle
build/test_cycle: tests/cycle.cpp $(tech_objects) build/moves/cycle.o build/moves/attempt.o build/refine/neighborhood.o build/refine/run_edit.o build/core/trim_contacts.o build/core/legality.o build/legality/polygon_fit.o build/legality/cut_spacing.o build/core/tree.o build/core/board.o build/legality/worker_window.o
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $^ -o $@

.PHONY: test-rules test-window
test-rules:
	PYTHONDONTWRITEBYTECODE=1 python3 tests/rules/run.py
	PYTHONDONTWRITEBYTECODE=1 python3 tests/rules/window_tile.py

test: test-window
test-window: build/test_window
	./build/test_window
build/test_window: tests/worker_window.cpp $(tech_objects) build/legality/worker_window.o build/core/board.o build/core/tree.o
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $^ -o $@

.PHONY: test-v5split
test: test-v5split
test-v5split: build/test_v5split
	./build/test_v5split
build/test_v5split: tests/v5_split.cpp $(tech_objects) build/legality/v5_split.o build/core/board.o build/core/tree.o build/legality/worker_window.o
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $^ -o $@

.PHONY: test-bridge
test: test-bridge
test-bridge: build/test_bridge
	./build/test_bridge
build/test_bridge: tests/bridge.cpp $(tech_objects) build/core/trim_contacts.o build/legality/end_jog.o build/legality/local_bridge.o build/legality/local_shove.o build/legality/local_edit.o build/legality/cut_spacing.o build/legality/polygon_fit.o build/legality/worker_window.o build/core/board.o build/core/tree.o build/io/def_writer.o build/io/def_pin_via.o build/core/verify.o
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $^ -o $@

.PHONY: test-readers
test: test-readers
test-readers: brx build/test_readers
	@test -n "$(ASAP7_LEF_DIR)" || { echo 'set ASAP7_LEF_DIR to the ASAP7 LEF directory (e.g. OpenROAD-flow-scripts/flow/platforms/asap7/lef)'; exit 1; }
	./build/test_readers $(ASAP7_LEF_DIR)/asap7_tech_1x_201209.lef
	bash tests/io/cli.sh
	bash tests/io/gcellgrid.sh

.PHONY: test-sky
test: test-sky
test-sky: brx
	bash tests/sky/offtrack.sh
	bash tests/sky/interior.sh

.PHONY: test-macro
test: test-macro
test-macro: brx
	bash tests/macro/conncheck.sh
	bash tests/macro/exits.sh
	bash tests/macro/sweep.sh

build/test_readers: tests/readers.cpp $(filter-out build/main.o,$(objects))
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $^ -o $@

.PHONY: test-flow test-library test-deck
flow_platform := $(ASAP7_LEF_DIR)
test-library: build/test_library
	./build/test_library $(foreach vt,R L SL,$(flow_platform)/asap7sc7p5t_28_$(vt)_1x_220121a.lef)
build/test_library: tests/flow/library.cpp $(filter-out build/main.o,$(objects))
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $^ -o $@
test-flow: brx test-library
	bash tests/flow/replay.sh
test-deck: test-access-drc
	bash tests/deck/run.sh

.PHONY: test-escape
test: test-escape
test-escape: build/test_escape
	./build/test_escape
build/test_escape: tests/flow/escape_validation.cpp include/brx/occupancy.hpp include/brx/bucket_grid.hpp include/brx/rules.hpp $(tech_objects)
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $(filter %.cpp %.o,$^) -o $@

.PHONY: test-interval
test: test-interval
test-interval: build/test_interval
	./build/test_interval
build/test_interval: tests/flow/interval.cpp $(tech_objects) build/construct/interval_bridge.o
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $^ -o $@

# Accepts the original LEFs and placed DEF, and exercises binding without routing.
build/test_macro_bind: tests/flow/macro_bind.cpp $(filter-out build/main.o,$(objects))
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $^ -o $@

# Includes macro-landing: a private VIA45 M5 plate must carry its own min-area landing
# (swerv_wrapper round4 Min Area markers). 11 single-thread DRT probes, ~2 s.
.PHONY: test-access-drc
test: test-access-drc
test-access-drc: brx
	PYTHONDONTWRITEBYTECODE=1 python3 tests/flow/small_drc.py

.PHONY: test-end-bounds
test: test-end-bounds
test-end-bounds: build/test_end_bounds
	./build/test_end_bounds
build/test_end_bounds: tests/flow/end_bounds.cpp include/brx/end_bounds.hpp include/brx/fixed_tips.hpp $(tech_objects)
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $(filter %.cpp %.o,$^) -o $@

# Two M5 pins only an M6 wire can join: brx must fail (rc 1, a V5.M6.AUX.2
# message), not write a default VIA56.
.PHONY: test-v5-unfitted
test: test-v5-unfitted
test-v5-unfitted: brx
	bash tests/flow/v5_unfitted.sh

# fakeram seed 20: a landing that closes only after a local edit of a neighbor net.
.PHONY: test-v5-neighbor
test: test-v5-neighbor
test-v5-neighbor: brx
	bash tests/flow/v5_neighbor.sh

# Landing closure on boards cut from routed cva6 and async L3S0_0/STEER_net9
# (die-edge-*: M5 IO pins at the top die edge): each V5 that fitV5Ends leaves
# to a default VIA56 (V5.M6.AUX.2) must land flush, joined and clean, with the
# same trees at 1 and 8 threads.
.PHONY: test-v5-closure
test: test-v5-closure
test-v5-closure: build/test_v5_closure
	for c in tests/flow/v5-closure/*.case; do \
	  one=$$(./build/test_v5_closure $$c 1) || exit 1; echo "$$one"; \
	  many=$$(./build/test_v5_closure $$c 8 | grep digest) || exit 1; \
	  [ "$$(echo "$$one" | grep digest)" = "$$many" ] || { echo "$$c: closure differs at 1 and 8 threads"; exit 1; }; \
	done
build/test_v5_closure: tests/flow/v5_closure.cpp $(filter-out build/main.o,$(objects))
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $^ -o $@

.PHONY: test-reconnect-end
test: test-reconnect-end
test-reconnect-end: build/test_reconnect_end
	./build/test_reconnect_end
build/test_reconnect_end: tests/flow/reconnect_end.cpp $(filter-out build/main.o,$(objects))
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $^ -o $@

# prepareBoard's parallel layer replay must match serial insertion: a wide
# via landing on the next tracks belongs to the replay of its metal layer.
.PHONY: test-contact-to-run
test: test-contact-to-run
test-contact-to-run: build/test_contact_to_run
	for s in move physical floating lead; do ./build/test_contact_to_run $$s; done
build/test_contact_to_run: tests/flow/contact_to_run.cpp $(filter-out build/main.o,$(objects))
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $^ -o $@

.PHONY: test-floating-stub
test: test-floating-stub
test-floating-stub: build/test_floating_stub
	./build/test_floating_stub
build/test_floating_stub: tests/flow/floating_stub.cpp $(filter-out build/main.o,$(objects))
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $^ -o $@

.PHONY: test-apart-runs
test: test-apart-runs
test-apart-runs: build/test_apart_runs
	./build/test_apart_runs
build/test_apart_runs: tests/flow/apart_runs.cpp $(filter-out build/main.o,$(objects))
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $^ -o $@

.PHONY: test-ndr-spacing
test: test-ndr-clip
.PHONY: test-ndr-clip
test-ndr-clip: brx
	bash tests/flow/ndr_clip.sh

test: test-ndr-spacing
test-ndr-spacing: build/test_ndr_spacing
	./build/test_ndr_spacing
build/test_ndr_spacing: tests/flow/ndr_spacing.cpp $(filter-out build/main.o,$(objects))
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $^ -o $@

.PHONY: test-halo-bridge
test: test-halo-bridge
test-halo-bridge: build/test_halo_bridge
	./build/test_halo_bridge
build/test_halo_bridge: tests/flow/halo_bridge.cpp $(filter-out build/main.o,$(objects))
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $^ -o $@

.PHONY: test-board
test: test-board
test-board: build/test_board
	./build/test_board
build/test_board: tests/flow/board_landings.cpp $(filter-out build/main.o,$(objects))
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $^ -o $@

.PHONY: test-interval-edge
test: test-interval-edge
test-interval-edge: build/test_interval_edge
	./build/test_interval_edge
build/test_interval_edge: tests/flow/interval_edge.cpp $(filter-out build/main.o,$(objects))
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $^ -o $@

# V5 splits past the nearest 32 M7 columns: both V5s fit, none left default.
.PHONY: test-v5-split-flow
test: test-v5-split-flow
test-v5-split-flow: brx
	bash tests/flow/v5_split.sh

# riscv32i macro-pin crop: routed V5s must pass the stock deck's V5.M6.AUX.2.
.PHONY: test-v5-macro
test: test-v5-macro
test-v5-macro: brx
	bash tests/flow/v5_macro.sh

# tools/floatcheck.py (independent DEF connectivity: floating metal, opens;
# corner-only contact is no connection) on a hand-made fixture and mutations.
.PHONY: test-floatcheck
test: test-floatcheck
test-floatcheck:
	bash tests/float/run.sh

# Nangate45 pe_sync_test: no terminal may rely on a RECT patch (OpenROAD RCX
# drops them); jogs go out as wires, and the audit refuses RECT jogs. ~2 s.
.PHONY: test-rectjog
test: test-rectjog
test-rectjog: brx
	bash tests/float/rectjog.sh

# tools/samegeom.py compares resolved geometry: NDR widths, DEF vias, units.
.PHONY: test-samegeom
test: test-samegeom
test-samegeom:
	bash tests/float/samegeom.sh

# Jog wires attach at the jog's own points (pin cut, routed coordinate),
# whatever merging and fill do to its rectangle, and stay inside it at
# OpenDB precision; the audit joins a jog only through its end points and
# refuses a RECT-only pair even with another terminal open. Nangate45.
.PHONY: test-jog-attach
test: test-jog-attach
test-jog-attach: build/test_jog_attach
	@[ -n "$${NG45_LEF_DIR:-$${FLOW_HOME:-}}" ] || { echo "test-jog-attach: set NG45_LEF_DIR (or FLOW_HOME)"; exit 1; }
	@mkdir -p build/jog_attach
	NG45_LEF_DIR="$${NG45_LEF_DIR:-$$FLOW_HOME/platforms/nangate45/lef}" sh -c '\
	  ./build/test_jog_attach build/jog_attach/jog_attach.def && ./build/test_jog_attach def1000 && \
	  ./build/test_jog_attach grow build/jog_attach && ./build/test_jog_attach w075 build/jog_attach'
build/test_jog_attach: tests/flow/jog_attach.cpp $(filter-out build/main.o,$(objects))
	@mkdir -p $(@D)
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $^ -o $@

# tools/spefconn.py --def on a real SPEF of the jog_attach nets and mutations:
# a missing or duplicated net or terminal is an incomplete SPEF (rc 2).
.PHONY: test-spefconn
test: test-spefconn
test-spefconn:
	bash tests/rcx/spefconn.sh

# Extraction of the jog_attach nets (OpenROAD RCX in docker, then
# tools/spefconn.py): no island. Needs docker; not part of make test.
.PHONY: test-rcx-jog-attach
test-rcx-jog-attach: build/test_jog_attach
	bash tests/rcx/jog_attach.sh

# Nangate45 gcd: wrong-way metal2 jogs are wire-wide, so no routed metal2 is
# wide metal (tools/widemetal.py, FreePDK45 METAL2.5 class). ~2 s.
.PHONY: test-widejog
test: test-widejog
test-widejog: brx
	bash tests/widejog/run.sh
	bash tests/widejog/widemetal.sh

# Same-net jog wires as metal: a construction path is not committed when its
# jogs and the net's earlier ones merge into wide metal or leave a narrow
# slot; chains of touching jogs stay narrower than wide metal; no jog on a
# layer whose default width is inexact in DEF units. Nangate45, ~1 s.
.PHONY: test-jog-union
test: test-jog-union
test-jog-union: build/test_jog_union
	@[ -n "$${NG45_LEF_DIR:-}" ] || { echo "test-jog-union: set NG45_LEF_DIR"; exit 1; }
	bash tests/widejog/jog_union.sh build/test_jog_union
build/test_jog_union: tests/flow/jog_union.cpp $(filter-out build/main.o,$(objects))
	@mkdir -p $(@D)
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $^ -o $@

# leon3_vta_noc crop: a same-net M4 gap of 11 nm between a private macro lead
# and a routed run on its track must be filled. 1 brx + 1 DRT probe, ~5 s.
.PHONY: test-macro-lead-gap
test: test-macro-lead-gap
test-macro-lead-gap: brx
	PYTHONDONTWRITEBYTECODE=1 python3 tests/flow/macro_lead_gap.py

test: test-route-windows
.PHONY: test-route-windows
test-route-windows: build/test_route_windows
	./build/test_route_windows
build/test_route_windows: tests/flow/route_windows.cpp include/brx/route_windows.hpp include/brx/tech.hpp
	@mkdir -p $(@D) $(TMPDIR)
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $< -o $@

# A twig steps only when no higher-priority twig stepping in the same sweep
# claims a cell of its window (cva6 _073790_ lost its pins to neighbors).
test: test-twig-batches
.PHONY: test-twig-batches
test-twig-batches: build/test_twig_batches
	./build/test_twig_batches
build/test_twig_batches: tests/flow/twig_batches.cpp include/brx/twig_batches.hpp include/brx/tech.hpp
	@mkdir -p $(@D) $(TMPDIR)
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $< -o $@

# A chain of window forks must not nest OpenMP tasks on one thread's stack.
test: test-route-window-depth
.PHONY: test-route-window-depth
test-route-window-depth: build/test_route_window_depth
	./build/test_route_window_depth
build/test_route_window_depth: tests/flow/route_window_depth.cpp include/brx/route_windows.hpp include/brx/tech.hpp
	@mkdir -p $(@D) $(TMPDIR)
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $< -o $@

# A nested push back onto the net a shove is moving must keep that net's
# run indices: sky130hd jpeg lost an occupancy entry and shorted on met2.
.PHONY: test-shove
test: test-shove
test-shove: build/test_shove
	./build/test_shove
build/test_shove: tests/flow/shove_reentry.cpp $(filter-out build/main.o,$(objects))
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $^ -o $@

# A failed retract that merges runs must rescan: the last run moves into a
# slot clearRegion has already passed.
.PHONY: test-retract
test: test-retract
test-retract: build/test_retract
	./build/test_retract
build/test_retract: tests/flow/shove_retract.cpp $(filter-out build/main.o,$(objects))
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $^ -o $@


# Refinement commit: a one-thread team must not divide 0/0 into a spread
# threshold, cell IDs of a 50 mm die exceed int, and a long bus records each
# predecessor once. The sanitizers abort on the first report.
test: test-refine-commit
.PHONY: test-refine-commit
test-refine-commit: build/test_refine_commit
	./build/test_refine_commit
build/test_refine_commit: tests/refine_commit.cpp include/brx/commit_cells.hpp include/brx/tech.hpp
	@mkdir -p $(@D) $(TMPDIR)
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp -fsanitize=float-divide-by-zero,float-cast-overflow,signed-integer-overflow -fno-sanitize-recover=all $< -o $@

# A contact-graph shortcut between parallel runs that overlap past the last
# track of the adjacent layer reads only real tracks (nangate45 dynamic_node).
.PHONY: test-shortcut-edge
test: test-shortcut-edge
test-shortcut-edge: build/test_shortcut_edge
	./build/test_shortcut_edge
build/test_shortcut_edge: tests/flow/shortcut_edge.cpp $(filter-out build/main.o,$(objects))
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $^ -o $@

# A wave's unbuildable dip must not claim the intervals a buildable path needs.
.PHONY: test-entry-cuts
test: test-entry-cuts
test-entry-cuts: build/test_entry_cuts
	./build/test_entry_cuts
build/test_entry_cuts: tests/flow/entry_cuts.cpp $(tech_objects) build/construct/interval_bridge.o
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $^ -o $@

# R2 on the actual track grid: the physical check sees the occupancy's
# neighbour track, also at a 37 nm M2 step (tests/flow/r2_grid.cpp).
.PHONY: test-r2-grid
test: test-r2-grid
test-r2-grid: build/test_r2_grid
	./build/test_r2_grid
build/test_r2_grid: tests/flow/r2_grid.cpp $(filter-out build/main.o,$(objects))
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $^ -o $@

# Local closure stops, rc != 0, when two repairs undo each other
# (tests/flow/closure_progress.cpp). Without the progress guard it never
# returns; the timeout only bounds the test.
.PHONY: test-closure-progress
test: test-closure-progress
test-closure-progress: build/test_closure_progress
	timeout 120 ./build/test_closure_progress
build/test_closure_progress: tests/flow/closure_progress.cpp $(filter-out build/main.o,$(objects))
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $^ -o $@

# Local closure clears an M2 end in a fixed tip's corner keepout by trading
# two other nets' M3 trunks and then growing the run, all in one patch
# (tests/flow/fixed_facing.cpp, the ASAP7 swerv_wrapper _2118_ spot).
.PHONY: test-fixed-facing
test: test-fixed-facing
test-fixed-facing: build/test_fixed_facing
	./build/test_fixed_facing
build/test_fixed_facing: tests/flow/fixed_facing.cpp $(filter-out build/main.o,$(objects))
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $^ -o $@

# A pin reaches its own M3 branch by shifting a neighbouring crossbar
# between tracks. Rejected joins restore both of the neighbour's V2 cuts.
.PHONY: test-pin-jog
test: test-pin-jog
test-pin-jog: build/test_pin_jog
	NG45_LEF_DIR="$${NG45_LEF_DIR:-$${FLOW_HOME:?set NG45_LEF_DIR or FLOW_HOME}/platforms/nangate45/lef}" ./build/test_pin_jog
build/test_pin_jog: tests/flow/pin_jog.cpp $(filter-out build/main.o,$(objects))
	@mkdir -p $(@D) $(TMPDIR)
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $^ -o $@
