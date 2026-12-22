// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/io/reader.hpp"
#include <charconv>
#include <cmath>
#include <cctype>
#include <fstream>
#include <limits>

namespace brx::io {
string readText(const string &path) {
  std::ifstream f(path, std::ios::binary | std::ios::ate);
  if (!f)
    throw std::runtime_error("cannot open " + path);
  auto size = f.tellg();
  if (size < 0)
    throw std::runtime_error("cannot size " + path);
  string s(static_cast<size_t>(size), '\0');
  f.seekg(0);
  if (!f.read(s.data(), size))
    throw std::runtime_error("cannot read " + path);
  return s;
}
void Reader::error(const string &s) const {
  throw std::runtime_error(path + ":" + std::to_string(line) + ": " + s);
}
void Reader::next() {
  for (;;) {
    while (cursor < text.size() && std::isspace(static_cast<unsigned char>(text[cursor])))
      line += text[cursor++] == '\n';
    if (cursor == text.size() || text[cursor] != '#')
      break;
    while (cursor < text.size() && text[cursor] != '\n')
      ++cursor;
  }
  start = cursor;
  token.clear();
  if (eof())
    return;
  char ch = text[cursor++];
  if (ch == '"') {
    token += ch;
    while (cursor < text.size()) {
      char c = text[cursor++];
      token += c;
      line += c == '\n';
      if (c == '"')
        return;
      if (c == '\\' && cursor < text.size())
        token += text[cursor++];
    }
    error("unterminated quoted string");
  }
  if (ch == '(' || ch == ')' || ch == ';') {
    token += ch;
    return;
  }
  // Copy ordinary spans in one operation. Backslashes quote exactly the
  // following byte, including whitespace and delimiters.
  static const auto special = [] {
    std::array<bool, 256> table{};
    for (unsigned i = 0; i < table.size(); ++i)
      table[i] = std::isspace(i) || i == '(' || i == ')' || i == ';' || i == '#' || i == '\\';
    return table;
  }();
  cursor = start;
  do {
    size_t begin = cursor;
    while (cursor < text.size() && !special[static_cast<unsigned char>(text[cursor])])
      ++cursor;
    token.append(text, begin, cursor - begin);
    if (cursor == text.size() || text[cursor] != '\\')
      break;
    if (++cursor == text.size())
      error("incomplete name escape");
    token += text[cursor++];
  } while (cursor < text.size());
}
string Reader::take() {
  if (eof())
    error("unexpected end of file");
  string t = std::move(token);
  next();
  return t;
}
bool Reader::accept(std::string_view s) {
  if (eof() || token != s)
    return false;
  next();
  return true;
}
void Reader::expect(std::string_view s) {
  if (!accept(s))
    error("expected " + string(s) + ", found '" + token + "'");
}
int Reader::integer() {
  int n;
  auto [end, err] = std::from_chars(token.data(), token.data() + token.size(), n);
  if (err != std::errc{} || end != token.data() + token.size() || n < -100000000 || n > 100000000)
    error("invalid or out-of-range integer '" + token + "'");
  next();
  return n;
}
int Reader::nm() {
  char *end = nullptr;
  double n = std::strtod(token.c_str(), &end);
  if (token.empty() || *end || !std::isfinite(n) || std::abs(n) > 100000)
    error("invalid LEF distance '" + token + "'");
  next();
  return static_cast<int>(std::nearbyint(n * 1000));
}
Point Reader::point() {
  expect("(");
  Point p{integer(), integer()};
  expect(")");
  return p;
}
void Reader::statement() {
  while (!accept(";"))
    take();
}
void Reader::end(const string &name) {
  while (!accept("END"))
    take();
  expect(name);
}
} // namespace brx::io
