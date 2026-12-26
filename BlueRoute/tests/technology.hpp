// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
// Unit tests run on the ASAP7 technology LEF: $ASAP7_LEF_DIR, or the
// OpenROAD-flow-scripts platform copy.
#include "brx/io/design.hpp"
#include "brx/io/technology.hpp"
#include <cstdlib>

inline void loadTechnology() {
  const char *dir = std::getenv("ASAP7_LEF_DIR");
  std::string path = std::string(dir && *dir ? dir : "OpenROAD-flow-scripts/flow/platforms/asap7/lef") +
                     "/asap7_tech_1x_201209.lef";
  brx::io::Library lib;
  brx::io::readLef(path, lib);
  brx::io::buildTechnology(lib, "");
}
