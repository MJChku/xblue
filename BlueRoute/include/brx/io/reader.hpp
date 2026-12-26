// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/io/design.hpp"
#include <string_view>
#include <stdexcept>

namespace brx::io {
// DEF database units per micron. LEF lengths convert to these units.
inline int dbuPerMicron = 1000;
class Reader {
  const string &text;
  string path, escaped; // escaped holds a name token with backslashes removed
  std::string_view token; // into text, or into escaped
  size_t cursor = 0, start = 0, line = 1;
  void next();

public:
  Reader(const string &source, string file, size_t offset = 0)
      : text(source), path(std::move(file)), cursor(offset) {
    next();
  }
  const string &source() const { return text; }
  const string &file() const { return path; }
  void resumeAt(size_t offset);
  std::string_view peek() const { return token; }
  size_t position() const { return start; }
  size_t lineNumber() const { return line; }
  bool eof() const { return start == text.size(); }
  [[noreturn]] void error(const string &) const;
  string take();
  bool accept(std::string_view);
  void expect(std::string_view);
  int integer();
  int nm();
  Point point();
  void statement();
  void end(const string &name);
};
void readMacro(Reader &, Library &);
void readLayer(Reader &, Library &);
void readVia(Reader &, Library &);
void readPort(Reader &, Design &);
void readSpecial(Reader &, Design &, const Library &);
void readObstruction(Reader &, Design &, bool fill);
void readDefVia(Reader &, Design &, const Library &);
void readNdr(Reader &, Design &, const Library &);
} // namespace brx::io
