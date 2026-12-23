// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include <fstream>
// Exercise the in-memory API across different grid dimensions in one process.
#include "routing/core/io.hpp"
#include "routing/parallel/route.hpp"

int main(int argc, char** argv) {
    if (argc < 3 || argc % 2 == 0) return 1;
    for (int i = 1; i < argc; i += 2) {
        std::ifstream input(argv[i]);
        if (!input) return 1;
        const auto instance = routing::readCase(input);
        routing::Solution solution;
        if (int status = routing::solve(instance, solution)) return status;
        if (!routing::writeLayout(argv[i+1], instance, solution)) return 1;
    }
}
