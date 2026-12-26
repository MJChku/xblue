// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/io/reader.hpp"
#include "brx/io/technology.hpp"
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
  vector<struct PendingAccess> pendingAccess;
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
struct PendingAccess {
  int net, term;
  vector<Shape> shapes;
  string where;
};
struct SignalBinding {
  vector<int *> owners;
  vector<MacroPort> macroPorts;
  vector<PendingAccess> pending;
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
    term.defConnection = int(u);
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
            return routingLayer(s.layer) >= 0;
          })) {
        term.acc.clear();
        result.macroPorts.push_back(
            {int(i), int(u), &c, place({"", 0, 0, m.width, m.height}, c.orient, c.at, m.width, m.height),
             shapes});
      } else if (term.acc.empty())
        result.pending.push_back({int(i), int(u), shapes, instance + "/" + pin + " (" + c.master + ")"});
      output = p.direction == "OUTPUT";
    }
    for (auto &s : shapes)
      if (int layer = physicalLayer(s.layer); layer >= 0)
        pinGeometry[i].push_back({{layer, s.x1, s.y1, s.x2, s.y2}, int(u)});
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
      result.pending.clear();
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
      for (auto &p : result.pending)
        bindings.pendingAccess.push_back(move(p));
    }
  }
}
// Pins that enclose no pin cut pad get pads sticking out of them, in net
// order, each clear of every other owner's pin-layer metal.
bool accessOpen(int id, Cand a) {
  return CUT[0].check(a.x, a.y, id) >= 0 && OCC[0].isFree(a.x, a.y - LI[0].pad, a.y + LI[0].pad, id);
}
void protrudingPins(const Library &lib, const Design &d, Bindings &bindings) {
  // A pin whose every in-pin cut conflicts with fixed metal, cuts or placed
  // leads (a necessary condition of pin access) takes the fallbacks as
  // well. Leads can block further pins: repeat.
  vector<vector<char>> done(NETS.size());
  for (int id = 0; id < int(NETS.size()); ++id)
    done[id].assign(NETS[id].terms.size(), 0);
  for (auto &p : bindings.pendingAccess)
    done[p.net][p.term] = 1;
  vector<pair<int, int>> rowsLead0;
  for (int i = 0; i < rule::prlRows[0]; ++i)
    rowsLead0.push_back({rule::prlWidth[0][i], rule::prlSpacing[0][i]});
  // The leads alone, to find the in-pin cuts they block.
  Leads mine{{PIN.spacing, PIN.width, PIN.rows},
             {rule::parallelSpacing[0], 2 * rule::halfWidth[0], rowsLead0},
             {rule::cutSpacing[0], 0, {}, rule::cutDiagonalSpacing[0]},
             {0, 0, {}},
             {0, 0, {}}};
  // Leads: the pending terminals that take one, their options and choices.
  deque<PendingAccess> leads;
  vector<vector<OffTrackAccess>> options;
  vector<int> pick;
  // The fixed shapes a lead installs: (shape, owner, own track).
  auto leadShapes = [](const OffTrackAccess &off, int net) {
    vector<tuple<Shape, int, int>> out;
    int track = off.track * KS;
    if (off.stacked) {
      for (const auto *m : {&off.landing, &off.landing1, &off.jog})
        out.push_back({*m, -2, INT_MIN});
      return out;
    }
    if (off.closed)
      out.push_back({off.landing1, net, track});
    for (const auto *m : {&off.landing, &off.jog, &off.wire})
      out.push_back({*m, net, track});
    return out;
  };
  // What the leads add to the occupancy accessOpen reads: intervals on
  // routing-layer-0 tracks and pin cuts.
  unordered_map<int, vector<array<int, 3>>> leadOcc;
  map<pair<int, int>, vector<array<int, 3>>> leadCuts;
  constexpr int CUTBIN = 14;
  auto indexLeads = [&]() {
    leadOcc.clear();
    leadCuts.clear();
    for (size_t i = 0; i < leads.size(); ++i) {
      if (pick[i] < 0)
        continue;
      const auto &off = options[i][pick[i]];
      int net = leads[i].net;
      for (auto &[shape, owner, own] : leadShapes(off, net)) {
        auto f = fixedSpan(shape, true);
        if (f.l != 0)
          continue;
        for (int t = trackCeil(0, f.c1 - f.reach + 1); onTrack(0, t) && t < f.c2 + f.reach; t = trackStep(0, t, 1))
          leadOcc[t].push_back({f.a - f.extra, f.b + f.extra, own == INT_MIN || t == own ? owner : -2});
      }
      int x = off.cutY * KS, y = off.cutX * KS;
      leadCuts[{x >> CUTBIN, y >> CUTBIN}].push_back({x, y, net});
    }
  };
  auto blockedByLead = [&](int id, Cand a) {
    int x = a.y / KS, y = a.x / KS;
    Shape cut{cutLayerName[0], x - cutHalfX[0], y - cutHalfY[0], x + cutHalfX[0], y + cutHalfY[0]};
    Shape landing{LI[0].name, x - rule::upperPad[0], y - rule::upperCross[0], x + rule::upperPad[0], y + rule::upperCross[0]};
    int across = pinPadAcross(a.alt), along = pinPadAlong(a.alt);
    Shape pad{PIN.name, x - across, y - along, x + across, y + along};
    if (!mine.cuts0.clear(cut, id) || !mine.metal0.clear(landing, id) || !mine.pins.clear(pad, id))
      return true;
    if (auto it = leadOcc.find(a.x); it != leadOcc.end()) {
      int lo = a.y - LI[0].pad - LI[0].S, hi = a.y + LI[0].pad + LI[0].S;
      for (auto [l, h, owner] : it->second)
        if (owner != id && h > lo && l < hi)
          return true;
    }
    for (int i = (a.x >> CUTBIN) - 1; i <= (a.x >> CUTBIN) + 1; ++i)
      for (int j = (a.y >> CUTBIN) - 1; j <= (a.y >> CUTBIN) + 1; ++j)
        if (auto it = leadCuts.find({i, j}); it != leadCuts.end())
          for (auto [cx, cy, net] : it->second)
            if ((cx != a.x || cy != a.y) && rule::cutConflict(0, abs(cx - a.x), abs(cy - a.y)))
              return true;
    return false;
  };
  // Pin cut landings a terminal must take: those of a pin whose cuts all
  // sit on one layer-0 track, where its candidates' landings overlap.
  unordered_map<int, vector<array<int, 3>>> sureLandings;
  {
    int p0 = rule::upperPad[0] * KS;
    for (int id = 0; id < int(NETS.size()); ++id)
      for (const auto &t : NETS[id].terms) {
        const auto &acc = t.acc;
        if (acc.empty() || any_of(acc.begin(), acc.end(), [&](Cand a) { return a.via != 0 || a.x != acc[0].x; }))
          continue;
        int lo = INT_MIN, hi = INT_MAX;
        for (auto a : acc)
          lo = max(lo, a.y - p0), hi = min(hi, a.y + p0);
        if (lo < hi)
          sureLandings[acc[0].x].push_back({lo, hi, id});
      }
  }
  // The stub from a pin cut to the nearest next-layer column on either
  // side must clear the other nets' sure landings on its track.
  auto stubBlocked = [&](int id, Cand a) {
    auto it = sureLandings.find(a.x);
    if (it == sureLandings.end())
      return false;
    int p0 = rule::upperPad[0] * KS, p1 = rule::lowerPad[1] * KS;
    // The nearest columns at or below and at or above the cut.
    size_t i = lowerTrackIndex(1, a.y);
    vector<int> columns;
    if (i < TRK[1].size())
      columns.push_back(TRK[1][i]);
    if (i > 0 && (i == TRK[1].size() || TRK[1][i] != a.y))
      columns.push_back(TRK[1][i - 1]);
    for (int c : columns) {
      int lo = min(a.y - p0, c - p1), hi = max(a.y + p0, c + p1);
      if (none_of(it->second.begin(), it->second.end(), [&](const array<int, 3> &l) {
            return l[2] != id && l[0] - hi < LI[0].S && lo - l[1] < LI[0].S;
          }))
        return false;
    }
    return true;
  };
  auto scanBlocked = [&]() {
    indexLeads();
    // The tests only read the board: run them in parallel, then record the
    // blocked terminals in net order.
    vector<char> blocked(NETS.size());
#pragma omp parallel for schedule(dynamic, 256)
    for (int id = 0; id < int(NETS.size()); ++id)
      for (int u = 0; u < int(NETS[id].terms.size()); ++u) {
        const auto &acc = NETS[id].terms[u].acc;
        if (done[id][u] || acc.empty() || any_of(acc.begin(), acc.end(), [](Cand a) { return a.via != 0; }))
          continue;
        // Only the cuts pin access can choose (assignAccess) count.
        if (any_of(acc.begin(), acc.end(), [&](Cand a) {
              return onTrack(0, a.x) && brx::pinViewSafe(id, u, a) && accessOpen(id, a) && !blockedByLead(id, a) &&
                     !stubBlocked(id, a);
            }))
          continue;
        done[id][u] = 2;
        blocked[id] = 1;
      }
    for (int id = 0; id < int(NETS.size()); ++id)
      for (int u = 0; blocked[id] && u < int(NETS[id].terms.size()); ++u) {
        if (done[id][u] != 2)
          continue;
        done[id][u] = 1;
        PendingAccess p{id, u, {}, NETS[id].name + " terminal " + to_string(u) + ": every in-pin cut is blocked"};
        for (const auto &g : pinGeometry[id])
          if (g.terminal == u && g.rect.layer == 0)
            p.shapes.push_back({PIN.name, g.rect.x1, g.rect.y1, g.rect.x2, g.rect.y2});
        bindings.pendingAccess.push_back(move(p));
      }
    sort(bindings.pendingAccess.begin(), bindings.pendingAccess.end(),
         [](const PendingAccess &a, const PendingAccess &b) { return tie(a.net, a.term) < tie(b.net, b.term); });
  };
  scanBlocked();
  // Without pending terminals no lead is placed: only the pin-layer shapes
  // (for the spare pads) are needed.
  const bool leadsNeeded = !bindings.pendingAccess.empty();
  vector<pair<int, int>> rows0;
  for (int i = 0; i < rule::prlRows[0]; ++i)
    rows0.push_back({rule::prlWidth[0][i], rule::prlSpacing[0][i]});
  vector<pair<int, int>> rows1;
  for (int i = 0; i < rule::prlRows[1]; ++i)
    rows1.push_back({rule::prlWidth[1][i], rule::prlSpacing[1][i]});
  Leads state{{PIN.spacing, PIN.width, PIN.rows},
              {rule::parallelSpacing[0], 2 * rule::halfWidth[0], rows0},
              {rule::cutSpacing[0], 0, {}, rule::cutDiagonalSpacing[0]},
              {rule::parallelSpacing[1], 2 * rule::halfWidth[1], rows1},
              {rule::cutSpacing[1], 0, {}, rule::cutDiagonalSpacing[1]}};
  auto &pins = state.pins;
  auto addTo = [&](Leads &to, const Shape &s, int owner) {
    if (physicalLayer(s.layer) == 0)
      to.pins.add(s, owner);
    else if (!leadsNeeded)
      return;
    else if (routingLayer(s.layer) == 0)
      to.metal0.add(s, owner);
    else if (routingLayer(s.layer) == 1)
      to.metal1.add(s, owner);
    else if (cutLayer(s.layer) == 0)
      to.cuts0.add(s, owner);
    else if (cutLayer(s.layer) == 1)
      to.cuts1.add(s, owner);
  };
  auto add = [&](const Shape &s, int owner) { addTo(state, s, owner); };
  for (auto &p : d.ports) {
    auto it = bindings.netId.find(p.net);
    for (auto &s : p.shapes)
      add(s, it == bindings.netId.end() ? -2 : it->second);
  }
  // Cells and fixed shapes in parallel chunks. Whether a shape is clear of
  // the others does not depend on their order in a bin.
  // Rectangles per layer of state (pins, metal0, cuts0, metal1, cuts1).
  auto slot = [&](const Shape &s) {
    if (physicalLayer(s.layer) == 0)
      return 0;
    if (!leadsNeeded)
      return -1;
    if (routingLayer(s.layer) == 0)
      return 1;
    if (routingLayer(s.layer) == 1)
      return 3;
    if (cutLayer(s.layer) == 0)
      return 2;
    if (cutLayer(s.layer) == 1)
      return 4;
    return -1;
  };
  LayerShapes *layers[5] = {&state.pins, &state.metal0, &state.cuts0, &state.metal1, &state.cuts1};
  {
    constexpr size_t chunk = 2048;
    size_t chunks = (d.cells.size() + chunk - 1) / chunk;
    vector<vector<LayerShapes::Rect>> parts[5];
    for (auto &p : parts)
      p.resize(chunks);
#pragma omp parallel for schedule(dynamic, 1)
    for (size_t part = 0; part < chunks; ++part)
      for (size_t cell = part * chunk; cell < min(d.cells.size(), (part + 1) * chunk); ++cell) {
        const auto &c = d.cells[cell];
        const auto &m = *bindings.masters[cell];
        auto put = [&](const Shape &s, int owner) {
          if (int k = slot(s); k >= 0) {
            Shape p = place(s, c.orient, c.at, m.width, m.height);
            parts[k][part].push_back({p.x1, p.y1, p.x2, p.y2, owner});
          }
        };
        for (auto &s : m.obs)
          put(s, -2);
        for (size_t pin = 0; pin < m.pins.size(); ++pin)
          for (auto &s : m.pins[pin].shapes)
            put(s, bindings.pinOwners[bindings.pinOffsets[cell] + pin]);
      }
    for (int k = 0; k < 5; ++k)
      layers[k]->addAll(parts[k]);
  }
  {
    constexpr size_t chunk = 16384;
    size_t chunks = (d.fixed.size() + chunk - 1) / chunk;
    vector<vector<LayerShapes::Rect>> parts[5];
    for (auto &p : parts)
      p.resize(chunks);
#pragma omp parallel for schedule(dynamic, 1)
    for (size_t part = 0; part < chunks; ++part)
      for (size_t i = part * chunk; i < min(d.fixed.size(), (part + 1) * chunk); ++i)
        if (const auto &s = d.fixed[i]; slot(s) >= 0)
          parts[slot(s)][part].push_back({s.x1, s.y1, s.x2, s.y2, -2});
    for (int k = 0; k < 5; ++k)
      layers[k]->addAll(parts[k]);
  }
  // Special-net via cuts matter only to leads.
  if (leadsNeeded)
    for (auto &run : d.fixedCuts)
      if (int k = cutLayer(run.first.layer); k == 0 || k == 1) {
        Shape e = run.first;
        for (int i = 0; i < run.count; ++i) {
          add(e, -2);
          e.x1 += run.step.x, e.x2 += run.step.x, e.y1 += run.step.y, e.y2 += run.step.y;
        }
      }
  (void)lib;
  LayerShapes landings(rule::parallelSpacing[0], 2 * rule::halfWidth[0], rows0);
  auto addLandings = [&](int id, const vector<Cand> &acc) {
    for (auto a : acc)
      if (a.via == 0) {
        int x = a.y / KS, y = a.x / KS;
        landings.add({LI[0].name, x - rule::upperPad[0], y - rule::upperCross[0], x + rule::upperPad[0], y + rule::upperCross[0]}, id);
      }
  };
  if (leadsNeeded)
    for (int id = 0; id < int(NETS.size()); ++id)
      for (const auto &t : NETS[id].terms)
        addLandings(id, t.acc);
  // Leads are placed in order, each on its first clear option, first
  // keeping off other pins' cut landings. A pin with no clear option
  // re-chooses jointly with the placed leads around it (depth-first search).
  // Options are clear of everything but leads, which can move.
  Leads base = leadsNeeded ? state : Leads{{0, 0, {}}, {0, 0, {}}, {0, 0, {}}, {0, 0, {}}, {0, 0, {}}};
  vector<array<int, 4>> boxes;
  int margin = 2 * rule::pitch[0] + max(PIN.spacing, rule::parallelSpacing[0]) + rule::cutSpacing[0];
  auto put = [&](int i, int o, bool add) {
    placeLead(options[i][o], leads[i].net, state, add);
    placeLead(options[i][o], leads[i].net, mine, add);
    pick[i] = add ? o : -1;
  };
  auto firstFit = [&](int i, const LayerShapes *avoid) {
    for (int o = 0; o < int(options[i].size()); ++o)
      if (fits(options[i][o], leads[i].net, state, avoid))
        return o;
    return -1;
  };
  for (int round = 0; !bindings.pendingAccess.empty(); ++round) {
    if (round == 8)
      throw runtime_error("no supported via access for " + bindings.pendingAccess.front().where);
    size_t first = leads.size();
    for (auto &p : bindings.pendingAccess) {
      auto &term = NETS[p.net].terms[p.term];
      term.acc = protrudingAccess(p.shapes, p.net, pins, [&](Cand a) {
        return accessOpen(p.net, a) && !blockedByLead(p.net, a) && !stubBlocked(p.net, a);
      });
      if (term.acc.empty())
        leads.push_back(move(p));
      else {
        // Leads placed later may still block these cuts: scan them again.
        done[p.net][p.term] = 0;
        addLandings(p.net, term.acc);
        for (auto a : term.acc) {
          int x = a.y / KS, y = a.x / KS, across = pinPadAcross(a.alt), along = pinPadAlong(a.alt);
          base.pins.add({PIN.name, x - across, y - along, x + across, y + along}, p.net);
        }
      }
    }
    bindings.pendingAccess.clear();
    options.resize(leads.size());
    pick.resize(leads.size(), -1);
    for (size_t i = first; i < leads.size(); ++i) {
      array<int, 4> b{INT_MAX, INT_MAX, INT_MIN, INT_MIN};
      for (auto &s : leads[i].shapes)
        b = {min(b[0], s.x1 - margin), min(b[1], s.y1 - margin), max(b[2], s.x2 + margin), max(b[3], s.y2 + margin)};
      boxes.push_back(b);
    }
    // Options depend only on the shapes before this round: independent.
#pragma omp parallel for schedule(dynamic, 16)
    for (int i = int(first); i < int(leads.size()); ++i)
      options[i] = offTrackOptions(leads[i].shapes, leads[i].net, base, 64, NETS[leads[i].net].terms.size() < 2);
    for (int i = int(first); i < int(leads.size()); ++i) {
      int o = firstFit(i, &landings);
      if (o < 0)
        o = firstFit(i, nullptr);
      if (o >= 0) {
        put(i, o, true);
        continue;
      }
      vector<int> group{i};
      for (int j = 0; j < i; ++j)
        if (boxes[j][0] <= boxes[i][2] && boxes[i][0] <= boxes[j][2] && boxes[j][1] <= boxes[i][3] &&
            boxes[i][1] <= boxes[j][3])
          group.push_back(j);
      vector<int> saved;
      for (size_t g = 1; g < group.size(); ++g) {
        saved.push_back(pick[group[g]]);
        put(group[g], pick[group[g]], false);
      }
      // Joint re-choice: place the most constrained lead next (fewest
      // options still clear of the leads placed so far).
      long budget = 4000000;
      function<bool()> search = [&]() {
        int best = -1;
        vector<int> bestFit;
        for (int m : group) {
          if (pick[m] >= 0)
            continue;
          vector<int> fit;
          for (int o = 0; o < int(options[m].size()); ++o)
            if (fits(options[m][o], leads[m].net, state, nullptr))
              fit.push_back(o);
          budget -= options[m].size();
          if (fit.empty())
            return false;
          if (best < 0 || fit.size() < bestFit.size())
            best = m, bestFit = move(fit);
        }
        if (best < 0)
          return true;
        for (int o : bestFit) {
          if (budget <= 0)
            return false;
          put(best, o, true);
          if (search())
            return true;
          put(best, o, false);
        }
        return false;
      };
      if (!search())
        throw runtime_error("no supported via access for " + leads[i].where);
    }
    scanBlocked();
  }
  for (size_t i = 0; i < leads.size(); ++i) {
    const auto &p = leads[i];
    const auto &off = options[i][pick[i]];
    auto &net = NETS[p.net];
    auto &term = net.terms[p.term];
    int half = rule::halfWidth[0], track = off.track;
    CUT[0].add(off.cutY * KS, off.cutX * KS, p.net);
    if (off.stacked) {
      int half1 = rule::halfWidth[1];
      term.acc.clear();
      term.privateLead = true;
      term.ioL = 1;
      term.iot = off.cutX * KS;
      term.ioa = off.cutY * KS;
      net.leads.push_back({1, off.cutX * KS, (off.wire.y1 + half1) * KS, (off.wire.y2 - half1) * KS});
      net.leadCuts.push_back({0, off.cutY * KS, off.cutX * KS, off.alternate ? ViaForm::alternatePin : ViaForm::standard});
      net.leadCuts.push_back({1, off.cutY * KS, off.cutX * KS});
      net.jogs.push_back({0, off.jog.x1 + half, off.cutY, off.jog.x2 - half, off.cutY});
      CUT[1].add(off.cutY * KS, off.cutX * KS, p.net);
      // Off-track metal keeps even the net's own wires spaced.
      for (auto &[shape, owner, own] : leadShapes(off, p.net))
        installFixed(shape, owner, true, own);
      installFixed(off.wire, p.net, false);
      continue;
    }
    if (off.closed) {
      int half1 = rule::halfWidth[1];
      term.acc.clear();
      term.privateLead = true;
      term.ioL = 1;
      term.iot = off.column * KS;
      term.ioa = track * KS;
      net.leads.push_back({1, off.column * KS, (off.lead1.y1 + half1) * KS, (off.lead1.y2 - half1) * KS});
      net.leadCuts.push_back({1, track * KS, off.column * KS});
      CUT[1].add(track * KS, off.column * KS, p.net);
      installFixed(off.lead1, p.net, false);
    } else
      term.acc = accessPoints({off.wire});
    net.leads.push_back({0, track * KS, (off.wire.x1 + half) * KS, (off.wire.x2 - half) * KS});
    net.leadCuts.push_back({0, off.cutY * KS, off.cutX * KS, off.alternate ? ViaForm::alternatePin : ViaForm::standard});
    if (off.cutY != track) {
      // A jog wider than a wire: overlapping wires, at most a wire width
      // apart, that cover it (the writer merges them into one rectangle).
      int lo = off.jog.x1 + half, hi = off.jog.x2 - half;
      int pieces = max(1, (hi - lo + 2 * half - 1) / (2 * half));
      vector<int> xs{lo};
      for (int i = 1; i < pieces; ++i)
        xs.push_back(lo + int(1LL * (hi - lo) * i / pieces));
      if (hi != lo)
        xs.push_back(hi);
      for (int x : xs)
        net.jogs.push_back({0, x, min(off.cutY, track), x, max(off.cutY, track)});
    }
    for (auto &[shape, owner, own] : leadShapes(off, p.net))
      installFixed(shape, owner, true, own);
  }
  // Pins keep spare pads sticking out of them (onto another track, or to a
  // next-layer column for a stacked access), for when access gets stuck.
  indexLeads();
  SPARES.assign(NETS.size(), {});
  for (int id = 0; id < int(NETS.size()); ++id)
    SPARES[id].resize(NETS[id].terms.size());
#pragma omp parallel for schedule(dynamic, 256)
  for (int id = 0; id < int(NETS.size()); ++id)
    for (int u = 0; u < int(NETS[id].terms.size()); ++u) {
      auto &term = NETS[id].terms[u];
      const auto &acc = term.acc;
      if (acc.empty() || term.privateLead || any_of(acc.begin(), acc.end(), [&](Cand a) { return a.via != 0; }))
        continue;
      vector<Shape> shapes;
      for (const auto &g : pinGeometry[id])
        if (g.terminal == u && g.rect.layer == 0)
          shapes.push_back({PIN.name, g.rect.x1, g.rect.y1, g.rect.x2, g.rect.y2});
      SPARES[id][u] = spareAccess(shapes, id, acc, pins,
                                     [&](Cand a) { return accessOpen(id, a) && !blockedByLead(id, a); });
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
    size_t first = out.size();
    prepareFixed(s, owner, conservative, out);
    for (size_t i = first; i < out.size(); ++i)
      trackRange(out[i]);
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
          if (physicalLayer(s.layer) == 0 && !m.block)
            return; // a standard-cell pin cut is fully enclosed in the terminal pin
          auto rect = place(s, c.orient, c.at, m.width, m.height);
          bool ordinaryM2 = routingLayer(rect.layer) == 0 && rect.y2 - rect.y1 == LI[0].w / KS;
          keep(out, rect, owner, cutLayer(rect.layer) != 0 && !ordinaryM2);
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
Document load(const vector<string> &lefs, const string &path, const string &layerRange) {
  dbuPerMicron = defUnits(path);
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
  buildTechnology(lib, layerRange);
  lap("readLef");
  Design d = readDef(path, lib);
  transposeInput(lib, d);
  lap("readDef");
  installTracks(d);
  configureWindows(d.gcellPitch, d.gcellOrigin, d.maxSpacing);
  lap("installTracks");
  Document doc;
  doc.firstNet = d.firstNet;
  Bindings bindings;
  indexPlacement(lib, d, bindings);
  lap("indexPlacement");
  connectSignals(d, bindings, doc);
  lap("connectSignals");
  // NDR spacing classes, one per rule that asks more than the default
  // spacing on some routing layer (rules in name order).
  anyNdr = false;
  ndrClass.assign(NETS.size(), -1);
  ndrSpacing.clear();
  {
    map<string, int> classOf;
    for (const auto &[name, layers] : d.ruleSpacing) {
      array<int, NLMAX> spacing{};
      bool more = false;
      for (auto [l, value] : layers)
        if (l < NL && value > rule::parallelSpacing[l]) {
          spacing[l] = value * KS;
          more = true;
        }
      if (more) {
        classOf[name] = int(ndrSpacing.size());
        ndrSpacing.push_back(spacing);
      }
    }
    ndrTracks.assign(ndrSpacing.size(), 1);
    for (size_t c = 0; c < ndrSpacing.size(); ++c)
      for (int l = 0; l < NL; ++l)
        if (int sn = ndrSpacing[c][l]) {
          int k = 0;
          while (ndrAlong(l, (k + 1) * LI[l].tp, sn) >= 0)
            ++k;
          ndrTracks[c] = max(ndrTracks[c], 1 + 2 * k);
        }
    for (size_t i = 0; i < d.nets.size(); ++i)
      if (auto it = classOf.find(d.nets[i].ndr); it != classOf.end()) {
        ndrClass[i] = it->second;
        anyNdr = true;
      }
  }
  reserveFixed(lib, d, bindings);
  lap("reserveFixed");
  protrudingPins(lib, d, bindings);
  lap("protrudingPins");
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
  for (int k = 0; k < NL; ++k)
    CUT[k].mergeExclusions();
  lap("mergeExclusions");
  snapshotFixed();
  lap("snapshotFixed");
  toggleLandingClaims(true);
  toggleMacroClaims(true);
  reservePorts();
  lap("reservePorts");
  if (!bindings.macroPorts.empty()) {
    int claimed = 0;
    for (const auto &n : NETS)
      for (const auto &t : n.terms)
        claimed += t.macroExit[0] >= 0;
    cerr << "[macro] " << bindings.macroPorts.size() << " ports, " << claimed << " exits claimed, "
         << overlappedMacroExits() << " overlapped by other nets\n";
  }
  prepareViaNames(d, lib, doc);
  doc.text = std::move(d.text);
  lap("prepareViaNames");
  return doc;
}
} // namespace brx::io
