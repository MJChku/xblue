// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include <csignal>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <unistd.h>
#include "routing/parallel/route.hpp"

namespace {
void wallLimit(int){
  constexpr char message[]="ERROR hard wall-time limit exceeded\n";
  (void)!write(STDERR_FILENO,message,sizeof(message)-1);_exit(124);
}
}

int main(int argc, char** argv) {
    if (argc != 3) { std::cerr << "usage: router CASE.json OUTPUT.json\n"; return 1; }
    signal(SIGALRM, wallLimit);
    alarm(595);
    std::ifstream input(argv[1]);
    if (!input) { std::perror(argv[1]); return 1; }
    const auto instance = routing::readCase(input);
    try {
        return routing::solveToFile(instance, argv[2]);
    } catch (const std::invalid_argument& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
