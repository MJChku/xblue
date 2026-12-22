// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/io/board_input.hpp"
#include <iostream>

int main(int argc, char **argv) {
  if (argc < 3) {
    std::cerr << "usage: test_macro_bind tech.lef [library.lef ...] placed.def\n";
    return 2;
  }
  try {
    const std::vector<std::string> lefs(argv + 1, argv + argc - 1);
    const auto doc = brx::io::load(lefs, argv[argc - 1]);
    size_t macros = 0;
    for (const auto &net : NETS)
      for (const auto &term : net.terms)
        if (term.macroPort) {
          if (!onTrack(term.ioL, term.iot))
            throw std::runtime_error("unbound macro terminal on " + net.name);
          ++macros;
        }
    std::cout << "{\"nets\":" << doc.ends.size() << ",\"macro_terminals\":" << macros << "}\n";
    return 0;
  } catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
  }
}
