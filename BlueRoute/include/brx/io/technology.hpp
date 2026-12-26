// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/io/design.hpp"

namespace brx::io {
// Read the DEF's UNITS DISTANCE MICRONS without parsing the rest.
int defUnits(const string &defPath);
// Fill the routing stack, rules and default vias from the technology LEF.
// layerRange is "BOTTOM:TOP" or empty. An empty range starts above the
// lowest routing layer (the cell pin layer) and ends below the first layer
// that carries a rule brx does not model.
void buildTechnology(const Library &, const string &layerRange);
// When the lowest routing layer is vertical, swap x and y of the cell
// library and the design so routing sees it horizontal (TRANSPOSED).
void transposeInput(Library &, Design &);
} // namespace brx::io
