// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include <cstdint>
#include <optional>
#include <string>

namespace routing {
struct Config {
#define INTEGER(name, value, help) int name = value;
#define TEXT(name, value, help) std::string name = value;
#define SEED64(name, value, help) std::uint64_t name = value;
#define PRESENT(name, value, help) bool name = value;
#define PATH_OPTION(name, value, help) std::optional<std::string> name = value;
#define CONTEXT2(name, a, x, b, y, help) struct { int a = x, b = y; } name;
#define CONTEXT3(name, a, x, b, y, c, z, help) struct { int a = x, b = y, c = z; } name;
#include "routing/config/options.def"
#undef INTEGER
#undef TEXT
#undef SEED64
#undef PRESENT
#undef PATH_OPTION
#undef CONTEXT2
#undef CONTEXT3
    static Config fromEnvironment();
};

// Initialized before option-derived constants in every translation unit.
inline const Config config = Config::fromEnvironment();
}
