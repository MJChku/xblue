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

.PHONY: test
test: build/test_legality
	./build/test_legality

build/test_legality: tests/legality.cpp build/core/legality.o build/legality/polygon_fit.o build/legality/cut_spacing.o build/core/tree.o build/core/board.o build/legality/worker_window.o
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $^ -o $@

test: test-cycle
.PHONY: test-cycle
test-cycle: build/test_cycle
	./build/test_cycle
build/test_cycle: tests/cycle.cpp build/moves/cycle.o build/refine/neighborhood.o build/refine/run_edit.o build/core/trim_contacts.o build/core/legality.o build/legality/polygon_fit.o build/legality/cut_spacing.o build/core/tree.o build/core/board.o build/legality/worker_window.o
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $^ -o $@

.PHONY: test-rules test-window
test-rules:
	PYTHONDONTWRITEBYTECODE=1 python3 tests/rules/run.py
	PYTHONDONTWRITEBYTECODE=1 python3 tests/rules/window_tile.py

test: test-window
test-window: build/test_window
	./build/test_window
build/test_window: tests/worker_window.cpp build/legality/worker_window.o build/core/board.o build/core/tree.o
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $^ -o $@

.PHONY: test-bridge
test: test-bridge
test-bridge: build/test_bridge
	./build/test_bridge
build/test_bridge: tests/bridge.cpp build/core/trim_contacts.o build/legality/end_jog.o build/legality/local_bridge.o build/legality/local_shove.o build/legality/local_edit.o build/legality/cut_spacing.o build/legality/polygon_fit.o build/legality/worker_window.o build/core/board.o build/core/tree.o build/io/def_writer.o build/io/def_pin_via.o build/core/verify.o
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $^ -o $@

.PHONY: test-readers
test: test-readers
test-readers: brx build/test_readers
	@test -n "$(ASAP7_LEF_DIR)" || { echo 'set ASAP7_LEF_DIR to the ASAP7 LEF directory (e.g. OpenROAD-flow-scripts/flow/platforms/asap7/lef)'; exit 1; }
	./build/test_readers $(ASAP7_LEF_DIR)/asap7_tech_1x_201209.lef
	bash tests/io/cli.sh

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
build/test_escape: tests/flow/escape_validation.cpp include/brx/occupancy.hpp include/brx/bucket_grid.hpp include/brx/asap7/cut_spacing.hpp include/brx/asap7/parallel_overlap.hpp
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $< -o $@

.PHONY: test-interval
test: test-interval
test-interval: build/test_interval
	./build/test_interval
build/test_interval: tests/flow/interval.cpp build/construct/interval_bridge.o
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
build/test_end_bounds: tests/flow/end_bounds.cpp include/brx/end_bounds.hpp include/brx/fixed_tips.hpp
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $< -o $@

.PHONY: test-reconnect-end
test: test-reconnect-end
test-reconnect-end: build/test_reconnect_end
	./build/test_reconnect_end
build/test_reconnect_end: tests/flow/reconnect_end.cpp $(filter-out build/main.o,$(objects))
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $^ -o $@

# riscv32i macro-pin crop: routed V5s must pass the stock deck's V5.M6.AUX.2.
.PHONY: test-v5-macro
test: test-v5-macro
test-v5-macro: brx
	bash tests/flow/v5_macro.sh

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

