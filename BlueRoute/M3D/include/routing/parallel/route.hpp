// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/core/tree.hpp"

namespace routing {
// Return 0 for a verified solution, 2 for no legal parent, or 3 for a
// team/trace failure. Each call starts from pins with a fresh search state.
int solve(const Case& input, Solution& solution);

// Emit the layout at the original output boundary, before final diagnostics
// and optional trace I/O. Return 1 if the layout cannot be written.
int solveToFile(const Case& input, const std::string& path);
}
