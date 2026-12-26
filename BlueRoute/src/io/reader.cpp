// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/io/reader.hpp"
#include <charconv>
#include <algorithm>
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
void Reader::resumeAt(size_t offset) {
  // Resume after a verified range and retain line numbers for subsequent diagnostics.
  line += std::count(text.begin() + cursor, text.begin() + offset, '\n');
  cursor = offset;
  next();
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
  token = {};
  if (eof())
    return;
  char ch = text[cursor++];
  if (ch == '"') {
    // The token is the quoted text verbatim, escapes included.
    while (cursor < text.size()) {
      char c = text[cursor++];
      line += c == '\n';
      if (c == '"') {
        token = std::string_view(text).substr(start, cursor - start);
        return;
      }
      if (c == '\\' && cursor < text.size())
        line += text[cursor++] == '\n'; // escaped physical newline, as resumeAt counts
    }
    error("unterminated quoted string");
  }
  if (ch == '(' || ch == ')' || ch == ';') {
    token = std::string_view(text).substr(start, 1);
    return;
  }
  // Ordinary spans need no copy. Backslashes quote exactly the following
  // byte, including whitespace and delimiters.
  static const auto special = [] {
    std::array<bool, 256> table{};
    for (unsigned i = 0; i < table.size(); ++i)
      table[i] = std::isspace(i) || i == '(' || i == ')' || i == ';' || i == '#' || i == '\\';
    return table;
  }();
  cursor = start;
  while (cursor < text.size() && !special[static_cast<unsigned char>(text[cursor])])
    ++cursor;
  if (cursor == text.size() || text[cursor] != '\\') {
    token = std::string_view(text).substr(start, cursor - start);
    return;
  }
  escaped.assign(text, start, cursor - start);
  do {
    if (++cursor == text.size())
      error("incomplete name escape");
    line += text[cursor] == '\n';
    escaped += text[cursor++];
    size_t begin = cursor;
    while (cursor < text.size() && !special[static_cast<unsigned char>(text[cursor])])
      ++cursor;
    escaped.append(text, begin, cursor - begin);
  } while (cursor < text.size() && text[cursor] == '\\');
  token = escaped;
}
string Reader::take() {
  if (eof())
    error("unexpected end of file");
  string t(token);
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
    error("expected " + string(s) + ", found '" + string(token) + "'");
}
int Reader::integer() {
  int n;
  auto [end, err] = std::from_chars(token.data(), token.data() + token.size(), n);
  if (err != std::errc{} || end != token.data() + token.size() || n < -100000000 || n > 100000000)
    error("invalid or out-of-range integer '" + string(token) + "'");
  next();
  return n;
}
int Reader::nm() {
  string t(token);
  char *end = nullptr;
  double n = std::strtod(t.c_str(), &end);
  if (t.empty() || *end || !std::isfinite(n) || std::abs(n) > 100000)
    error("invalid LEF distance '" + t + "'");
  next();
  return static_cast<int>(std::nearbyint(n * dbuPerMicron));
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
