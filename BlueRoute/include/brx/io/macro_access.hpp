// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/io/board_input.hpp"
namespace brx::io {
struct MacroPort {
  int net, terminal;
  const Component *cell;
  Shape boundary;
  vector<Shape> shapes;
};
bool enclosedM4Access(const MacroPort &, const Shape &, const std::function<bool(const Shape &)> &freeM3);
void prepareViaNames(const Design &, const Library &, Document &);
void declareUsedVias(Document &);
void connectMacroPorts(const vector<MacroPort> &, const Library &, const Design &);
} // namespace brx::io
