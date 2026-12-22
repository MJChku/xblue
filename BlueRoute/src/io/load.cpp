// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/fixed_tips.hpp"
#include "brx/io/board_input.hpp"
#include "brx/window_rules.hpp"
#include "brx/io/macro_access.hpp"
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
  vector<MacroPort> macroPorts;
  // Instance and pin indices address a contiguous owner table. All reference
  // strings belong to the parsed Design for the lifetime of these bindings.
  unordered_map<string_view, size_t> cells;
  vector<const Master *> masters;
  vector<size_t> pinOffsets;
  vector<int> pinOwners, portOwners;
  unordered_map<string_view, const Port *> ports;
  unordered_map<string_view, int> netId;
};
void indexPlacement(const Library &lib, const Design &d, Bindings &bindings) {
  bindings.cells.reserve(d.cells.size());
  bindings.netId.reserve(d.nets.size());
  bindings.portOwners.assign(d.ports.size(), -2);
  size_t pins = 0;
  for (auto &c : d.cells) {
    auto master = lib.masters.find(c.master);
    if (master == lib.masters.end())
      throw runtime_error("unknown master " + c.master + " on " + c.name);
    if (!bindings.cells.emplace(c.name, bindings.masters.size()).second)
      throw runtime_error("duplicate component " + c.name);
    const auto &m = master->second;
    bindings.masters.push_back(&m);
    bindings.pinOffsets.push_back(pins);
    pins += m.pins.size();
    auto box = place({"", 0, 0, m.width, m.height}, c.orient, c.at, m.width, m.height);
    if (box.x1 < 0 || box.x2 > d.width || box.y1 < 0 || box.y2 > d.height)
      throw runtime_error("component outside die: " + c.name);
  }
  bindings.pinOwners.assign(pins, -2);
  for (auto &p : d.ports)
    if (!bindings.ports.emplace(p.name, &p).second)
      throw runtime_error("duplicate IO pin " + p.name);
}
struct SignalBinding {
  vector<int *> owners;
  vector<MacroPort> macroPorts;
  exception_ptr error;
};
void bindSignal(size_t i, const Design &d, Bindings &bindings, SignalBinding &result) {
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
  n.terms.resize(src.terms.size());
  n.crit = n.name.rfind("clknet", 0) == 0;
  for (size_t u = 0; u < src.terms.size(); ++u) {
    const auto &[instance, pin] = src.terms[u];
    auto &term = n.terms[u];
    bool output = false;

    vector<Shape> shapes;
    if (instance == "PIN") {
      auto it = bindings.ports.find(pin);
      if (it == bindings.ports.end() || it->second->net != n.name)
        throw runtime_error("unknown or mismatched IO " + pin + " on " + n.name);
      const auto &p = *it->second;
      result.owners.push_back(&bindings.portOwners[&p - d.ports.data()]);
      ioAccess(term, p);
      shapes = p.shapes;
      output = p.direction == "INPUT";
    } else {
      auto it = bindings.cells.find(instance);
      if (it == bindings.cells.end())
        throw runtime_error("unknown component " + instance + " on " + n.name);
      size_t cell = it->second;
      const auto &c = d.cells[cell];
      const auto &m = *bindings.masters[cell];
      const auto &p = m.pin(pin);
      result.owners.push_back(&bindings.pinOwners[bindings.pinOffsets[cell] + (&p - m.pins.data())]);
      shapes.reserve(p.shapes.size());
      for (const auto &s : p.shapes)
        shapes.push_back(place(s, c.orient, c.at, m.width, m.height));
      term.acc = accessPoints(shapes);
      bool blockPort =
          m.block && none_of(term.acc.begin(), term.acc.end(), [](Cand a) { return a.via == 0; });
      if ((term.acc.empty() || blockPort) && any_of(shapes.begin(), shapes.end(), [](const Shape &s) {
            return s.layer >= "M2" && s.layer <= "M7";
          })) {
        term.acc.clear();
        result.macroPorts.push_back(
            {int(i), int(u), &c, place({"", 0, 0, m.width, m.height}, c.orient, c.at, m.width, m.height),
             shapes});
      } else if (term.acc.empty())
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
}
void connectSignals(const Design &d, Bindings &bindings, Document &doc) {
  NETS.resize(d.nets.size());
  pinGeometry.resize(d.nets.size());
  doc.ends.reserve(d.nets.size());
  constexpr size_t batch = 4096;
  vector<SignalBinding> pending(min(batch, d.nets.size()));
  for (size_t first = 0; first < d.nets.size(); first += batch) {
    size_t count = min(batch, d.nets.size() - first);
#pragma omp parallel for schedule(static) if(count >= 256)
    for (size_t j = 0; j < count; ++j) {
      auto &result = pending[j];
      result.owners.clear();
      result.macroPorts.clear();
      try {
        bindSignal(first + j, d, bindings, result);
      } catch (...) {
        result.error = current_exception();
      }
    }
    // Geometry and access candidates are private to each net. Commit only
    // shared ownership and macro-port ordering in original DEF order.
    for (size_t j = 0; j < count; ++j) {
      size_t i = first + j;
      const auto &src = d.nets[i];
      auto &result = pending[j];
      if (!bindings.netId.emplace(src.name, i).second)
        throw runtime_error("duplicate net " + src.name);
      if (result.error)
        rethrow_exception(result.error);
      for (size_t u = 0; u < result.owners.size(); ++u) {
        int &owner = *result.owners[u];
        if (owner != -2)
          throw runtime_error("terminal connected twice: " + src.terms[u].first + " " + src.terms[u].second);
        owner = int(i);
      }
      doc.ends.push_back(src.semicolon);
      for (auto &port : result.macroPorts)
        bindings.macroPorts.push_back(move(port));
    }
  }
}
void reserveFixed(const Library &lib, const Design &d, const Bindings &bindings) {
  // Prepare rectangles in parallel chunks, in DEF order: IO pins, cells,
  // then fixed shapes. Errors surface in that order too.
  constexpr size_t cellChunk = 2048, fixedChunk = 16384;
  size_t cellChunks = (d.cells.size() + cellChunk - 1) / cellChunk;
  size_t fixedChunks = (d.fixed.size() + fixedChunk - 1) / fixedChunk;
  vector<vector<FixedRect>> chunks(1 + cellChunks + fixedChunks);
  vector<exception_ptr> errors(chunks.size());
  auto keep = [](vector<FixedRect> &out, const Shape &s, int owner, bool conservative) {
    FixedRect f;
    if (prepareFixed(s, owner, conservative, f)) {
      trackRange(f);
      out.push_back(f);
    }
  };
#pragma omp parallel for schedule(dynamic, 1)
  for (size_t chunk = 0; chunk < chunks.size(); ++chunk) try {
    auto &out = chunks[chunk];
    if (chunk == 0) {
      for (auto &p : d.ports)
        for (auto &s : p.shapes) {
          auto it = bindings.netId.find(p.net);
          if (!lib.layers.count(s.layer))
            throw runtime_error("unknown IO layer " + s.layer + " on " + p.name);
          keep(out, s, it == bindings.netId.end() ? -2 : it->second, it == bindings.netId.end());
        }
    } else if (chunk <= cellChunks) {
      size_t first = (chunk - 1) * cellChunk;
      for (size_t cell = first; cell < min(d.cells.size(), first + cellChunk); ++cell) {
        const auto &c = d.cells[cell];
        const auto &m = *bindings.masters[cell];
        auto put = [&](const Shape &s, int owner) {
          if (s.layer == "M1" && !m.block)
            return; // standard-cell VIA12 is fully enclosed in the terminal pin
          auto rect = place(s, c.orient, c.at, m.width, m.height);
          bool ordinaryM2 = rect.layer == "M2" && rect.y2 - rect.y1 == 18;
          keep(out, rect, owner, rect.layer != "V1" && !ordinaryM2);
        };
        for (auto &s : m.obs)
          put(s, -2);
        for (size_t pin = 0; pin < m.pins.size(); ++pin) {
          int id = bindings.pinOwners[bindings.pinOffsets[cell] + pin];
          for (auto &s : m.pins[pin].shapes)
            put(s, id);
        }
      }
    } else {
      size_t first = (chunk - 1 - cellChunks) * fixedChunk;
      for (size_t i = first; i < min(d.fixed.size(), first + fixedChunk); ++i) {
        const auto &s = d.fixed[i];
        if (!lib.layers.count(s.layer))
          throw runtime_error("unknown fixed layer " + s.layer);
        keep(out, s, -2, true);
      }
    }
  } catch (...) {
    errors[chunk] = current_exception();
  }
  for (auto &e : errors)
    if (e)
      rethrow_exception(e);
  for (auto &run : d.fixedCuts)
    if (!lib.layers.count(run.first.layer))
      throw runtime_error("unknown fixed layer " + run.first.layer);
  installFixedBatch(chunks, d.fixedCuts);
}
} // namespace
Document load(const vector<string> &lefs, const string &path) {
  // BRX_LOADTIME prints the wall time of each input step.
  const bool timed = getenv("BRX_LOADTIME");
  double mark = now();
  auto lap = [&](const char *step) {
    if (!timed)
      return;
    double t = now();
    cerr << "[loadtime] " << step << ' ' << fixed << setprecision(3) << t - mark << " s\n";
    mark = t;
  };
  Library lib;
  for (auto &f : lefs)
    readLef(f, lib);
  validateTech(lib);
  lap("readLef");
  Design d = readDef(path, lib);
  lap("readDef");
  installTracks(d);
  configureWindows(d.gcellPitch, d.gcellOrigin, d.maxSpacing);
  lap("installTracks");
  Document doc;
  Bindings bindings;
  indexPlacement(lib, d, bindings);
  lap("indexPlacement");
  connectSignals(d, bindings, doc);
  lap("connectSignals");
  reserveFixed(lib, d, bindings);
  lap("reserveFixed");
  sortFixedEnds();
  lap("sortFixedEnds");
  connectMacroPorts(bindings.macroPorts, lib, d);
  lap("connectMacroPorts");
  for (auto &n : NETS) {
    bounds(n);
    for (auto &t : n.terms)
      n.routingTop = max(n.routingTop, t.ioL);
  }
  lap("bounds");
  toggleMacroClaims(false);
  toggleLandingClaims(false);
  for (auto &grid : CUT)
    grid.mergeExclusions();
  lap("mergeExclusions");
  snapshotFixed();
  lap("snapshotFixed");
  toggleLandingClaims(true);
  toggleMacroClaims(true);
  reservePorts();
  lap("reservePorts");
  prepareViaNames(d, lib, doc);
  doc.text = std::move(d.text);
  lap("prepareViaNames");
  return doc;
}
} // namespace brx::io
