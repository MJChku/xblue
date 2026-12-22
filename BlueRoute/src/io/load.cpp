// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/io/board_input.hpp"
#include "brx/window_rules.hpp"
namespace brx::io {
namespace {
void ioAccess(Term &t, const Port &port) {
  // Keep the original centre contact when on track. Other ports may have
  // several rectangles or an off-centre shape which still covers a track.
  for (const auto &s : port.shapes)
    for (int l = 0; l < NL; ++l)
      if (s.layer == LI[l].name) {
        bool h = LI[l].vert;
        int lo = (h ? s.y1 : s.x1) * KS, hi = (h ? s.y2 : s.x2) * KS;
        int track = lo + (hi - lo) / 2;
        if (!onTrack(l, track))
          track = trackCeil(l, lo);
        if (!onTrack(l, track) || track > hi)
          continue;
        t.ioL = l;
        t.iot = track;
        t.ioa = (h ? s.x1 + s.x2 : s.y1 + s.y2) * (KS / 2);
        if (t.ioa < 0 || t.ioa > (h ? DIEY : DIEX))
          throw runtime_error("IO outside die: " + port.name);
        return;
      }
  throw runtime_error("no routing track intersects IO " + port.name);
}
void bounds(Net &n) {
  int x0 = INT_MAX, y0 = INT_MAX, x1 = 0, y1 = 0;
  for (auto &term : n.terms)
    for (int i = 0; i < ncand(term); ++i) {
      int x = termX(term, i), y = termY(term, i);
      if (x < 0 || y < 0 || x > DIEX || y > DIEY)
        throw runtime_error("terminal outside die on " + n.name);
      x0 = min(x0, x);
      x1 = max(x1, x);
      y0 = min(y0, y);
      y1 = max(y1, y);
    }
  if (n.terms.empty())
    x0 = y0 = 0;
  n.bx0 = x0;
  n.bx1 = x1;
  n.by0 = y0;
  n.by1 = y1;
  n.hpwl = (x1 - x0) + (long long)(y1 - y0);
}
struct Bindings {
  unordered_map<string, const Component *> cells;
  unordered_map<string, const Port *> ports;
  unordered_map<string, int> netId;
  map<pair<string, string>, int> owners;
};
void indexPlacement(const Library &lib, const Design &d, Bindings &bindings) {
  for (auto &c : d.cells) {
    if (!lib.masters.count(c.master))
      throw runtime_error("unknown master " + c.master + " on " + c.name);
    if (!bindings.cells.emplace(c.name, &c).second)
      throw runtime_error("duplicate component " + c.name);
    const auto &m = lib.masters.at(c.master);
    auto box = place({"", 0, 0, m.width, m.height}, c.orient, c.at, m.width, m.height);
    if (box.x1 < 0 || box.x2 > d.width || box.y1 < 0 || box.y2 > d.height)
      throw runtime_error("component outside die: " + c.name);
  }
  for (auto &p : d.ports)
    if (!bindings.ports.emplace(p.name, &p).second)
      throw runtime_error("duplicate IO pin " + p.name);
}
void connectSignals(const Library &lib, const Design &d, Bindings &bindings, Document &doc) {
  NETS.resize(d.nets.size());
  pinGeometry.resize(d.nets.size());
  for (size_t i = 0; i < d.nets.size(); ++i) {
    auto &src = d.nets[i];
    auto &n = NETS[i];
    n.name = src.name;
    n.ndr = !src.ndr.empty();
    if (n.ndr && !d.rules.count(src.ndr))
      throw runtime_error("undefined NDR " + src.ndr + " on " + src.name);
    if (n.ndr && !d.rules.at(src.ndr).empty())
      throw runtime_error("unsupported " + d.rules.at(src.ndr) + " in NDR " + src.ndr + " on " + src.name);
    if (d.specialNets.count(src.name) && src.terms.size() > 1)
      throw runtime_error("signal terminals on existing SPECIALNET " + src.name +
                          " require incremental routing");
    if (!bindings.netId.emplace(n.name, i).second)
      throw runtime_error("duplicate net " + n.name);
    doc.ends.push_back(src.semicolon);
    n.terms.resize(src.terms.size());
    n.crit = n.name.rfind("clknet", 0) == 0;
    for (size_t u = 0; u < src.terms.size(); ++u) {
      const auto &[instance, pin] = src.terms[u];
      auto &term = n.terms[u];
      bool output = false;
      if (!bindings.owners.emplace(src.terms[u], i).second)
        throw runtime_error("terminal connected twice: " + instance + " " + pin);
      vector<Shape> shapes;
      if (instance == "PIN") {
        auto it = bindings.ports.find(pin);
        if (it == bindings.ports.end() || it->second->net != n.name)
          throw runtime_error("unknown or mismatched IO " + pin + " on " + n.name);
        const auto &p = *it->second;
        ioAccess(term, p);
        shapes = p.shapes;
        output = p.direction == "INPUT";
      } else {
        auto it = bindings.cells.find(instance);
        if (it == bindings.cells.end())
          throw runtime_error("unknown component " + instance + " on " + n.name);
        const auto &c = *it->second;
        const auto &m = lib.masters.at(c.master);
        const auto &p = m.pin(pin);
        for (auto s : p.shapes)
          shapes.push_back(place(s, c.orient, c.at, m.width, m.height));
        term.acc = accessPoints(shapes, c.at.y);
        if (term.acc.empty())
          throw runtime_error("no supported via access for " + instance + "/" + pin + " (" + c.master + ")");
        output = p.direction == "OUTPUT";
      }
      for (auto &s : shapes)
        if (s.layer.size() == 2 && s.layer[0] == 'M' && s.layer[1] >= '1' && s.layer[1] <= '7')
          pinGeometry[i].push_back({{s.layer[1] - '1', s.x1, s.y1, s.x2, s.y2}, int(u)});
      if (output && n.drv < 0)
        n.drv = u;
      n.halo |= pin == "CK" || pin == "G" || pin == "GN";
      n.crit |= n.halo || instance.rfind("clkbuf", 0) == 0 || instance.rfind("clkload", 0) == 0;
    }
    bounds(n);
  }
}
void reserveFixed(const Library &lib, const Design &d, const Bindings &bindings) {
  for (auto &p : d.ports)
    for (auto &s : p.shapes) {
      auto it = bindings.netId.find(p.net);
      if (!lib.layers.count(s.layer))
        throw runtime_error("unknown IO layer " + s.layer + " on " + p.name);
      installFixed(s, it == bindings.netId.end() ? -2 : it->second, it == bindings.netId.end());
    }
  for (auto &c : d.cells) {
    const auto &m = lib.masters.at(c.master);
    auto put = [&](Shape s, int owner) {
      if (s.layer == "M1")
        return; // standard-cell VIA12 is fully enclosed in the terminal pin
      auto rect = place(s, c.orient, c.at, m.width, m.height);
      bool ordinaryM2 = rect.layer == "M2" && rect.y2 - rect.y1 == 18;
      installFixed(rect, owner, rect.layer != "V1" && !ordinaryM2);
    };
    for (auto &s : m.obs)
      put(s, -2);
    for (auto &p : m.pins) {
      auto it = bindings.owners.find({c.name, p.name});
      int id = it == bindings.owners.end() ? -2 : it->second;
      for (auto &s : p.shapes)
        put(s, id);
    }
  }
  for (auto &s : d.fixed) {
    if (!lib.layers.count(s.layer))
      throw runtime_error("unknown fixed layer " + s.layer);
    installFixed(s, -2, true);
  }
}
} // namespace
Document load(const vector<string> &lefs, const string &path) {
  Library lib;
  for (auto &f : lefs)
    readLef(f, lib);
  validateTech(lib);
  Design d = readDef(path, lib);
  configureWindows(d.gcell ? d.gcell : 570, d.maxSpacing);
  installTracks(d);
  Document doc;
  Bindings bindings;
  indexPlacement(lib, d, bindings);
  connectSignals(lib, d, bindings, doc);
  reserveFixed(lib, d, bindings);
  snapshotFixed();
  reservePorts();
  doc.text = std::move(d.text);
  return doc;
}
} // namespace brx::io
