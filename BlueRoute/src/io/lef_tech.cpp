// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/io/reader.hpp"
#include <sstream>

namespace brx::io {
namespace {
// Split a LEF58 property value into its rules, one statement each.
void addProperty(Layer &l, const string &name, const string &value, const string &where) {
  std::istringstream input(value);
  vector<string> words{"PROPERTY", name};
  string word;
  auto flush = [&] {
    if (words.size() > 2)
      l.rules.push_back({words, where});
    words.resize(2);
  };
  while (input >> word) {
    for (size_t at; (at = word.find(';')) != string::npos;) {
      if (at)
        words.push_back(word.substr(0, at));
      flush();
      word.erase(0, at + 1);
    }
    if (!word.empty())
      words.push_back(word);
  }
  flush();
}
} // namespace
void readLayer(Reader &r, Library &lib) {
  string name = r.take();
  Layer l;
  int pitchX = 0, pitchY = 0;
  while (!r.accept("END")) {
    string where = r.file() + ":" + std::to_string(r.lineNumber());
    string key = r.take();
    if (key == "TYPE") {
      l.type = r.take();
      r.expect(";");
    } else if (key == "DIRECTION") {
      l.direction = r.take();
      r.expect(";");
    } else if (key == "WIDTH") {
      l.widthMicrons = std::strtod(string(r.peek()).c_str(), nullptr);
      l.width = r.nm();
      r.expect(";");
    } else if (key == "PITCH") {
      pitchX = pitchY = r.nm();
      if (r.peek() != ";")
        pitchY = r.nm();
      r.expect(";");
    } else if (key == "PROPERTY" && r.peek().rfind("LEF58_", 0) == 0) {
      string property = r.take(), value;
      while (!r.accept(";")) {
        string w = r.take();
        if (w.size() >= 2 && w.front() == '"')
          w = w.substr(1, w.size() - 2);
        value += " " + w;
      }
      addProperty(l, property, value, where);
    } else {
      vector<string> words{key};
      while (!r.accept(";")) {
        string w = r.take();
        if (w.size() >= 2 && w.front() == '"')
          w = w.substr(1, w.size() - 2);
        words.push_back(w);
      }
      l.rules.push_back({words, where});
    }
  }
  r.expect(name);
  // Tracks of a horizontal layer are spaced along y.
  l.pitch = l.direction == "HORIZONTAL" ? pitchY : pitchX;
  if (!lib.layers.emplace(name, l).second)
    r.error("duplicate layer " + name);
  lib.layerOrder.push_back(name);
}
void readVia(Reader &r, Library &lib) {
  string name = r.take(), layer;
  vector<Shape> shapes;
  if (r.peek() == "Default" || r.peek() == "DEFAULT") {
    r.take();
    lib.defaultVias.insert(name);
  }
  while (!r.accept("END")) {
    string key = r.take();
    if (key == "LAYER") {
      layer = r.take();
      r.expect(";");
    } else if (key == "RECT" && !layer.empty()) {
      shapes.push_back({layer, r.nm(), r.nm(), r.nm(), r.nm()});
      r.expect(";");
    } else if (key == "RESISTANCE" || key == "PROPERTY")
      r.statement();
    else
      r.error("unsupported LEF VIA attribute " + key);
  }
  r.expect(name);
  if (!lib.vias.emplace(name, std::move(shapes)).second)
    r.error("duplicate via " + name);
}
} // namespace brx::io
