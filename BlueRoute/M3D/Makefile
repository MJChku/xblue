# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
CXX ?= g++
BUILD ?= build
CPPFLAGS += -Iinclude
CXXFLAGS ?= -O2 -march=native
CXXFLAGS += -std=c++17 -fopenmp -ffp-contract=off
LDLIBS += -fopenmp
sources := $(wildcard src/*/*.cpp)
objects := $(patsubst %.cpp,$(BUILD)/%.o,$(sources))
all: $(BUILD)/router
$(BUILD)/router: $(BUILD)/src/app/main.o $(BUILD)/librouting.a
	$(CXX) $(LDFLAGS) $^ $(LDLIBS) -o $@
$(BUILD)/%.o: %.cpp
	@mkdir -p $(@D)
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -MMD -MP -c $< -o $@
-include $(objects:.o=.d)
.PHONY: all

core_objects := $(filter-out $(BUILD)/src/app/main.o,$(objects))
$(BUILD)/librouting.a: $(core_objects)
	$(AR) rcs $@ $^
$(BUILD)/score_layout: $(BUILD)/tests/score_layout.o $(BUILD)/librouting.a
	$(CXX) $(LDFLAGS) $^ $(LDLIBS) -o $@
$(BUILD)/replay: $(BUILD)/tests/replay.o $(BUILD)/librouting.a
	$(CXX) $(LDFLAGS) $^ $(LDLIBS) -o $@
-include $(BUILD)/tests/score_layout.d $(BUILD)/tests/replay.d

smoke golden delays replay: $(BUILD)/router $(BUILD)/score_layout $(BUILD)/replay
	python3 tests/golden.py $@ --router $(BUILD)/router --scorer $(BUILD)/score_layout --replay $(BUILD)/replay
.PHONY: smoke golden delays replay
