// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/config/config.hpp"
#include <cstdlib>

namespace routing {
Config Config::fromEnvironment() {
    Config result;
#define READ(name, assign) if (const char* s = std::getenv(#name)) { assign; }
#define INTEGER(name, value, help) READ(name, result.name = std::atoi(s))
#define TEXT(name, value, help) READ(name, result.name = s)
#define SEED64(name, value, help) READ(name, result.name = std::strtoull(s, nullptr, 10))
#define PRESENT(name, value, help) READ(name, result.name = s != nullptr)
#define PATH_OPTION(name, value, help) READ(name, result.name = s)
#define CONTEXT2(name, a, x, b, y, help) READ(name, result.name.a = result.name.b = std::atoi(s))
#define CONTEXT3(name, a, x, b, y, c, z, help) READ(name, result.name.a = result.name.b = result.name.c = std::atoi(s))
#include "routing/config/options.def"
#undef INTEGER
#undef TEXT
#undef SEED64
#undef PRESENT
#undef PATH_OPTION
#undef CONTEXT2
#undef CONTEXT3
#undef READ
    return result;
}
}
