// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/io/reader.hpp"
#include "brx/tech.hpp"
#include <sstream>

namespace brx::io {
namespace {
bool routed(const string &s) {
  return s.size() == 2 &&
         ((s[0] == 'M' && s[1] >= '1' && s[1] <= '7') || (s[0] == 'V' && s[1] >= '1' && s[1] <= '6'));
}
string normalize(const string &stmt) {
  string words;
  for (char c : stmt) {
    if (c == ';')
      words += " ; ";
    else
      words += c;
  }
  std::istringstream input(words);
  string out, word;
  while (input >> word) {
    double value;
    auto [last, error] = std::from_chars(word.data(), word.data() + word.size(), value);
    if (error == std::errc{} && last == word.data() + word.size()) {
      char buffer[64];
      auto result = std::to_chars(buffer, buffer + sizeof buffer, value);
      word.assign(buffer, result.ptr);
    }
    if (!out.empty())
      out += ' ';
    out += word;
  }
  return out;
}
// Rule clauses from the calibrated ASAP7 1x profile. Reject a changed deck
// before routing rather than applying measurements from another technology.
const std::map<string, std::multiset<string>> rawProfile{
#include "brx/asap7/lef_profile.inc"
};
const auto profile = []() {
  auto result = rawProfile;
  for (auto &[layer, clauses] : result) {
    clauses.clear();
    for (auto &c : rawProfile.at(layer))
      clauses.insert(normalize(c));
  }
  return result;
}();
} // namespace
void readLayer(Reader &r, Library &lib) {
  string name = r.take();
  Layer l;
  std::multiset<string> clauses;
  while (!r.accept("END")) {
    string key = r.take();
    if (key == "TYPE") {
      l.type = r.take();
      r.expect(";");
    } else if (key == "DIRECTION") {
      l.direction = r.take();
      r.expect(";");
    } else if (key == "WIDTH") {
      l.width = r.nm();
      r.expect(";");
    } else if (key == "PITCH") {
      l.pitch = r.nm();
      if (r.peek() != ";") {
        int other = r.nm();
        if (name == "M2" && l.pitch == 45)
          l.pitch = other;
        else if (routed(name) && other != l.pitch)
          r.error("asymmetric layer pitch");
      }
      r.expect(";");
    } else {
      string stmt = key;
      while (!r.accept(";")) {
        string w = r.take();
        if (w.size() >= 2 && w.front() == '"')
          w = w.substr(1, w.size() - 2);
        stmt += " " + w;
      }
      if (routed(name) && key != "OFFSET" && key.find("DENSITY") == string::npos)
        clauses.insert(normalize(stmt));
    }
  }
  r.expect(name);
  if (routed(name) && clauses != profile.at(name))
    r.error("unsupported ASAP7 rule profile on " + name);
  if (!lib.layers.emplace(name, l).second)
    r.error("duplicate layer " + name);
}
void readVia(Reader &r, Library &lib) {
  string name = r.take(), layer;
  vector<Shape> shapes;
  if (r.peek() == "Default" || r.peek() == "DEFAULT")
    r.take();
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
void validateTech(const Library &lib) {
  if (!lib.layers.count("M1") || lib.layers.at("M1").direction != "VERTICAL" ||
      lib.layers.at("M1").pitch != 36)
    throw std::runtime_error("incompatible ASAP7 M1");
  for (auto &[name, m] : lib.masters) {
    auto check = [&](const Shape &s) {
      if (!lib.layers.count(s.layer))
        throw std::runtime_error("unknown layer " + s.layer + " on " + name);
    };
    for (auto &s : m.obs)
      check(s);
    for (auto &p : m.pins)
      for (auto &s : p.shapes)
        check(s);
  }
  for (int k = 0; k < NL; ++k) {
    string lo = "M" + std::to_string(k + 1), hi = LI[k].name, cut = "V" + std::to_string(k + 1);
    auto metal = lib.layers.find(hi), bottom = lib.layers.find(lo), via = lib.layers.find(cut);
    if (metal == lib.layers.end() || bottom == lib.layers.end() || via == lib.layers.end() ||
        via->second.type != "CUT" || bottom->second.type != "ROUTING" || metal->second.type != "ROUTING" ||
        bottom->second.width != (k ? LI[k - 1].w / KS : 18) || metal->second.width != LI[k].w / KS ||
        metal->second.pitch != asap7::pitchNm[k] ||
        metal->second.direction != (k % 2 ? "VERTICAL" : "HORIZONTAL"))
      throw std::runtime_error("missing or incompatible ASAP7 layer " + lo + "/" + cut + "/" + hi);
    auto v = lib.vias.find(CI[k].name);
    if (v == lib.vias.end() || v->second.size() != 3)
      throw std::runtime_error("missing or unsupported via " + string(CI[k].name));
    int bx = bottom->second.width / 2, by = asap7::lowerPadNm[k], tx = asap7::upperPadNm[k],
        ty = metal->second.width / 2;
    if (k % 2) {
      std::swap(bx, by);
      std::swap(tx, ty);
    }
    auto require = [&](const string &layer, int x, int y) {
      for (auto &s : v->second)
        if (s.layer == layer && s.x1 == -x && s.x2 == x && s.y1 == -y && s.y2 == y)
          return;
      throw std::runtime_error("incompatible via " + v->first + " on " + layer);
    };
    require(lo, bx, by);
    require(hi, tx, ty);
    require(cut, std::min(bx, tx), std::min(by, ty));
  }
}
} // namespace brx::io
