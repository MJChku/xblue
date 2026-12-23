// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/core/layout.hpp"
#include "routing/core/types.hpp"

namespace routing {

void resetVerification();

bool verifyChanged(const Layout &layout,array<int,3> &classes);

bool verified(const Layout &layout, array<int,3> &classes);

bool checkedRoute(const Layout &layout);

} // namespace routing
