# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
cmake_minimum_required(VERSION 3.16)
project(routing_explore LANGUAGES CXX)
set(CMAKE_CXX_STANDARD 17)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)

if(NOT CMAKE_BUILD_TYPE AND NOT CMAKE_CONFIGURATION_TYPES)
  set(CMAKE_BUILD_TYPE Release CACHE STRING "Build type" FORCE)
endif()
find_package(OpenMP REQUIRED)
add_library(routing STATIC)
target_compile_features(routing PUBLIC cxx_std_17)
target_include_directories(routing PUBLIC include)
target_link_libraries(routing PUBLIC OpenMP::OpenMP_CXX)
target_compile_options(routing PUBLIC -ffp-contract=off "$<$<CONFIG:Release>:-O2;-march=native>")
target_sources(routing PRIVATE
  src/config/config.cpp
  src/construct/attachment.cpp
  src/construct/completion.cpp
  src/construct/constructor.cpp
  src/construct/embedding.cpp
  src/construct/planning.cpp
  src/construct/preparation.cpp
  src/construct/skeleton.cpp
  src/construct/twig_batch.cpp
  src/construct/twigs.cpp
  src/core/case.cpp
  src/core/geometry.cpp
  src/core/io.cpp
  src/core/layout.cpp
  src/core/tree.cpp
  src/core/verify.cpp
  src/parallel/exchange.cpp
  src/parallel/incumbent.cpp
  src/parallel/route.cpp
  src/parallel/session.cpp
  src/parallel/team.cpp
  src/parallel/worker.cpp
  src/refine/anneal.cpp
  src/refine/box.cpp
  src/refine/channel.cpp
  src/refine/compaction.cpp
  src/refine/crossover.cpp
  src/refine/cut_window.cpp
  src/refine/descent.cpp
  src/refine/group.cpp
  src/refine/junction.cpp
  src/refine/layer_projection.cpp
  src/refine/layer_strip.cpp
  src/refine/lift.cpp
  src/refine/make_room.cpp
  src/refine/room_input.cpp
  src/refine/chain_finish.cpp
  src/refine/pair.cpp
  src/refine/push.cpp
  src/refine/push_exchange.cpp
  src/refine/push_paths.cpp
  src/refine/push_wave.cpp
  src/refine/rebuild.cpp
  src/refine/regional.cpp
  src/refine/relayer.cpp
  src/refine/shove.cpp
  src/refine/strip.cpp
  src/refine/track_exchange.cpp
  src/refine/transfer.cpp
  src/refine/transplant.cpp
  src/refine/vacancy_wishes.cpp
  src/refine/vacancy_repair.cpp
  src/refine/vacancy_choices.cpp
  src/refine/vacancy_menu.cpp
  src/refine/walk_corridor.cpp
  src/refine/walk_bound.cpp
  src/refine/walk_sample.cpp
  src/refine/walk_splice.cpp
  src/refine/walk_guide.cpp
  src/refine/vacancy_walk.cpp
  src/refine/weave.cpp
  src/refine/window.cpp
  src/refine/witness.cpp
  src/schedule/budget.cpp
  src/schedule/clock.cpp
  src/schedule/phases.cpp
  src/search/walk_tiles.cpp
  src/search/walk_oracle.cpp
  src/search/walk_mask.cpp
  src/search/walk_search.cpp
  src/search/bounded.cpp
  src/search/attach.cpp
  src/search/cut.cpp
  src/search/repair_wave.cpp
  src/search/wave.cpp
)
add_executable(router src/app/main.cpp)
target_link_libraries(router PRIVATE routing)

include(CTest)
if(BUILD_TESTING)
  find_package(Python3 REQUIRED COMPONENTS Interpreter)
  add_executable(score_layout tests/score_layout.cpp)
  target_link_libraries(score_layout PRIVATE routing)
  add_executable(replay tests/replay.cpp)
  target_link_libraries(replay PRIVATE routing)
  set(M3D_REPO "$ENV{M3D_REPO}" CACHE PATH "Checkout containing the M3D checker and suites")
  if(M3D_REPO)
    foreach(mode smoke delays replay golden)
      add_test(NAME ${mode} COMMAND ${Python3_EXECUTABLE} ${CMAKE_CURRENT_SOURCE_DIR}/tests/golden.py
        ${mode} --router $<TARGET_FILE:router> --scorer $<TARGET_FILE:score_layout>
        --replay $<TARGET_FILE:replay> --repo ${M3D_REPO})
    endforeach()
    set_tests_properties(golden PROPERTIES LABELS long)
  endif()
endif()
