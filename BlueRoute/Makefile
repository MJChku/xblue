CXX ?= g++
CXXFLAGS ?= -O3 -g0
CPPFLAGS += -Iinclude
export TMPDIR := $(CURDIR)/build/tmp
# Directory holding asap7_tech_1x_201209.lef (needed only by `make test-readers`).
ASAP7_LEF_DIR ?=
export ASAP7_LEF_DIR
sources := $(wildcard src/*.cpp src/*/*.cpp)
objects := $(patsubst src/%.cpp,build/%.o,$(sources))

brx: $(objects)
	$(CXX) -fopenmp $^ -o $@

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
build/test_cycle: tests/cycle.cpp build/moves/cycle.o build/refine/neighborhood.o build/refine/run_edit.o build/core/legality.o build/legality/polygon_fit.o build/legality/cut_spacing.o build/core/tree.o build/core/board.o build/legality/worker_window.o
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
build/test_bridge: tests/bridge.cpp build/legality/end_jog.o build/legality/local_bridge.o build/legality/local_shove.o build/legality/local_edit.o build/legality/cut_spacing.o build/legality/polygon_fit.o build/legality/worker_window.o build/core/board.o build/core/tree.o build/io/def_writer.o build/core/verify.o
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $^ -o $@

.PHONY: test-readers
test: test-readers
test-readers: brx build/test_readers
	@test -n "$(ASAP7_LEF_DIR)" || { echo 'set ASAP7_LEF_DIR to the ASAP7 LEF directory (e.g. OpenROAD-flow-scripts/flow/platforms/asap7/lef)'; exit 1; }
	./build/test_readers $(ASAP7_LEF_DIR)/asap7_tech_1x_201209.lef
	bash tests/io/cli.sh

build/test_readers: tests/readers.cpp $(filter-out build/main.o,$(objects))
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -fopenmp $^ -o $@
