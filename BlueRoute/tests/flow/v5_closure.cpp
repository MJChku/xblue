// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "../technology.hpp"
#include "brx/io/board_input.hpp"
#include "brx/occupancy.hpp"
#include "brx/physical.hpp"
#include "brx/window_rules.hpp"
#include <fstream>
#include <sstream>

// V5 landing closure on boards cut from routed cva6 (tests/flow/v5-closure).
// Each case holds one net's tree and terminals as fitV5Ends left them, and
// the board within 2 um of its blocked V5 (other nets' metal and cuts as
// fixed, cut exclusions, the cva6 track grid). fitV5Ends cannot land the V5
// flush, so shipping wrote a default VIA56 there (V5.M6.AUX.2). Landing
// closure must land it, keep the net joined and add no rule error: no
// conductor stranded from the terminals, no M6 end within M6.S.2 of the
// net's own pin, and no change outside the captured window.
using namespace brx;
int main(int argc, char **argv) {
  // THREADS: closure evaluates a landing's rejoins side by side; the
  // digest of the trees it leaves must not depend on the thread count.
  if (argc != 2 && argc != 3) {
    cerr << "usage: test_v5_closure CASE [THREADS]\n";
    return 2;
  }
  if (argc == 3)
    omp_set_num_threads(stoi(argv[2]));
  loadTechnology();
  // A line "I FILE" reads another case (beside this one) in its place.
  vector<string> lines;
  function<bool(const string &)> load = [&](const string &path) {
    ifstream in(path);
    if (!in) {
      cerr << "cannot open " << path << "\n";
      return false;
    }
    for (string line; getline(in, line);)
      if (line.rfind("I ", 0) == 0) {
        string dir = path.substr(0, path.find_last_of('/') + 1);
        if (!load(dir + line.substr(2)))
          return false;
      } else
        lines.push_back(line);
    return true;
  };
  if (!load(argv[1]))
    return 2;
  io::Design d;
  Net net{};
  pinGeometry.resize(1);
  struct Metal {
    int l, t, lo, hi, owner, physical;
  };
  struct Cut {
    int k, x, y, owner, provisional;
  };
  vector<Metal> metal;
  vector<Cut> cuts;
  vector<array<int, 4>> exclusions, boxes;
  vector<int> boxLayers;
  // F: the board need not close; only the pin gaps are checked (a fit case).
  bool fitOnly = false;
  int dieX = 0, dieY = 0, scale = 0;
  // The captured window (DEF nm); a case without one checks no window.
  array<int, 4> window{INT_MIN, INT_MIN, INT_MAX, INT_MAX};
  for (const auto &line : lines) {
    istringstream s(line);
    string tag;
    if (!(s >> tag) || tag[0] == '#')
      continue;
    if (tag == "F")
      fitOnly = true;
    else if (tag == "D")
      s >> dieX >> dieY >> scale;
    else if (tag == "B")
      s >> window[0] >> window[1] >> window[2] >> window[3];
    else if (tag == "K") {
      io::Track g;
      s >> g.axis >> g.layer >> g.start >> g.count >> g.step;
      d.tracks.push_back(g);
    } else if (tag == "O") {
      Metal m;
      s >> m.l >> m.t >> m.lo >> m.hi >> m.owner >> m.physical;
      metal.push_back(m);
    } else if (tag == "C") {
      Cut c;
      s >> c.k >> c.x >> c.y >> c.owner >> c.provisional;
      cuts.push_back(c);
    } else if (tag == "X") {
      array<int, 4> e;
      s >> e[0] >> e[1] >> e[2] >> e[3];
      exclusions.push_back(e);
    } else if (tag == "XB") {
      int k;
      array<int, 4> b;
      s >> k >> b[0] >> b[1] >> b[2] >> b[3];
      boxLayers.push_back(k);
      boxes.push_back(b);
    } else if (tag == "N")
      s >> net.name >> tag >> net.routingTop;
    else if (tag == "R") {
      Seg r;
      s >> r.L >> r.t >> r.a >> r.b;
      net.segs.push_back(r);
    } else if (tag == "V") {
      Via v;
      int form;
      s >> v.k >> v.x >> v.y >> form;
      v.form = ViaForm(form);
      net.vias.push_back(v);
    } else if (tag == "T") {
      Term p;
      size_t u;
      string key;
      int macro, landing;
      s >> u >> key >> p.ioL >> p.iot >> p.ioa >> key >> p.chosen >> key >> key >> key >> key >> key >> macro >>
          key >> landing;
      p.macroPort = macro;
      p.needsLanding = landing;
      net.terms.resize(max(net.terms.size(), u + 1));
      net.terms[u] = p;
    } else if (tag == "TA" || tag == "TR") {
      size_t u;
      Cand a;
      s >> u >> a.x >> a.y >> a.via;
      (tag == "TA" ? net.terms.at(u).acc : net.terms.at(u).refineAccess).push_back(a);
    } else if (tag == "P") {
      PinShape p;
      s >> p.rect.layer >> p.rect.x1 >> p.rect.y1 >> p.rect.x2 >> p.rect.y2 >> p.terminal;
      pinGeometry[0].push_back(p);
    } else if (tag == "L" || tag == "A") {
      Seg r;
      s >> r.L >> r.t >> r.a >> r.b;
      (tag == "L" ? net.leads : net.accessLandings).push_back(r);
    } else if (tag == "Q") {
      Via v;
      int form;
      s >> v.k >> v.x >> v.y >> form;
      v.form = ViaForm(form);
      net.leadCuts.push_back(v);
    }
  }
  if (scale != KS) {
    cerr << argv[1] << ": case scale " << scale << " but KS " << KS << "\n";
    return 2;
  }
  d.height = dieX / KS;
  d.width = dieY / KS;
  io::installTracks(d);
  configureWindows({0, 0}, {0, 0}, 2000);
  for (auto [k, track, lo, hi] : exclusions) {
    auto &g = CUT[k];
    if (g.exclusions.empty())
      g.exclusions.resize(TRK[k].size());
    g.exclusions[trackIdx(k, track)].push_back({lo, hi});
  }
  for (size_t i = 0; i < boxes.size(); ++i)
    CUT[boxLayers[i]].exclusionBoxes.push_back(boxes[i]);
  for (int k = 0; k < NL; ++k)
    if (!CUT[k].exclusions.empty())
      CUT[k].mergeExclusions();
  // The net's own fixed metal (owner 1) stays its own; every other net's
  // metal and cuts are stationary obstacles.
  for (auto m : metal)
    OCC[m.l].add(m.t, m.lo, m.hi, m.owner == 1 ? 0 : -2, m.physical);
  for (auto c : cuts)
    CUT[c.k].add(c.x, c.y, c.owner == 1 ? 0 : -2, c.provisional);
  NETS.push_back(net);
  snapshotFixed();
  prepareBoard();

  static const Patch empty;
  View board{empty, empty};
  auto before = physicalErrors(0, layouts[0], board);
  before.merge(windowErrors(0, layouts[0], board));
  auto state = [&] {
    Net n = NETS[0];
    n.segs = layouts[0].runs;
    n.vias = layouts[0].cuts;
    return n;
  };
  // M6 metal of the net (wires and the M6 plates of V5 and V6) that ends
  // closer than the deck's M6.S.2 spacing (40 nm) to one of its own pin
  // shapes on M6, which the writer does not merge with it.
  auto pinGaps = [&](const Net &n) {
    set<tuple<int, int, int, int>> close;
    vector<array<int, 3>> m6;
    const int f = FLUSH, half = rule::halfWidth[f];
    auto out = emission(n, 0);
    for (auto w : out.wires)
      if (w.layer == f)
        m6.push_back({w.y1, w.x1 - LI[f].ext / KS, w.x2 + LI[f].ext / KS});
    for (auto r : out.patches)
      if (r.layer == f)
        m6.push_back({(r.y1 + r.y2) / 2, r.x1, r.x2});
    for (auto c : out.cuts)
      if (c.k == f || c.k == f + 1) {
        int pad = c.k == f ? rule::upperPad[f] : rule::lowerPad[f + 1], x = c.y / KS;
        int lo = x - pad, hi = x + pad;
        if (c.form == ViaForm::leftM6)
          lo = x - flushNear(), hi = x + flushFar();
        if (c.form == ViaForm::rightM6)
          lo = x - flushFar(), hi = x + flushNear();
        m6.push_back({c.x / KS, lo, hi});
      }
    for (auto [row, lo, hi] : m6)
      for (const auto &p : pinGeometry[0]) {
        auto r = p.rect;
        int gap = max(r.x1 - hi, lo - r.x2);
        if (r.layer == f + 1 && r.y1 < row + half && r.y2 > row - half && gap > 0 && gap < rule::endToEnd[f])
          close.insert({row, lo, hi, gap});
      }
    return close;
  };
  // Pin gaps of the input, before any landing fits.
  const auto gaps = pinGaps(state());
  // The deck's V5.M6.AUX.2 on the emitted M6: each merged M6 polygon (wires,
  // patches and plates on a row) takes at most one flush V5, at its end.
  auto flushErrors = [&](const Net &n) {
    set<pair<int, int>> bad;
    const int f = FLUSH;
    auto out = emission(n, 0);
    map<int, vector<pair<int, int>>> rows;
    for (auto w : out.wires)
      if (w.layer == f)
        rows[w.y1].push_back({w.x1 - LI[f].ext / KS, w.x2 + LI[f].ext / KS});
    for (auto r : out.patches)
      if (r.layer == f)
        rows[(r.y1 + r.y2) / 2].push_back({r.x1, r.x2});
    vector<pair<int, Via>> flush;
    for (auto c : out.cuts) {
      if (c.k != f && c.k != f + 1)
        continue;
      int x = c.y / KS, pad = c.k == f ? rule::upperPad[f] : rule::lowerPad[f + 1];
      if (c.form == ViaForm::leftM6)
        rows[c.x / KS].push_back({x - flushNear(), x + flushFar()});
      else if (c.form == ViaForm::rightM6)
        rows[c.x / KS].push_back({x - flushFar(), x + flushNear()});
      else
        rows[c.x / KS].push_back({x - pad, x + pad});
      if (c.k == f && (c.form == ViaForm::leftM6 || c.form == ViaForm::rightM6))
        flush.push_back({c.x / KS, c});
    }
    map<int, vector<pair<int, int>>> merged;
    for (auto &[row, spans] : rows) {
      sort(spans.begin(), spans.end());
      for (auto sp : spans)
        if (!merged[row].empty() && sp.first <= merged[row].back().second)
          merged[row].back().second = max(merged[row].back().second, sp.second);
        else
          merged[row].push_back(sp);
    }
    map<pair<int, int>, int> count;
    for (auto [row, c] : flush) {
      int x = c.y / KS;
      for (auto [lo, hi] : merged[row])
        if (lo <= x && x <= hi) {
          ++count[{row, lo}];
          if (c.form == ViaForm::leftM6 ? lo != x - flushNear() : hi != x + flushNear())
            bad.insert({row, x});
        }
    }
    for (auto [row, c] : flush)
      for (auto [lo, hi] : merged[row])
        if (lo <= c.y / KS && c.y / KS <= hi && count[{row, lo}] > 1)
          bad.insert({row, c.y / KS});
    return bad;
  };
  // The deck's M4.S.5/M5.S.5 (and any layer with a minimum parallel run):
  // the net's emitted metal on a track next to another net's metal runs
  // beside it for less than the minimum run.
  auto shortRuns = [&](const Net &n) {
    set<array<int, 5>> bad;
    auto out = emission(n, 0);
    map<pair<int, int>, vector<pair<int, int>>> rows;
    for (auto w : out.wires)
      if (rule::minimumOverlap(w.layer)) {
        bool v = LI[w.layer].vert;
        int e = LI[w.layer].ext;
        rows[{w.layer, (v ? w.y1 : w.x1) * KS}].push_back({(v ? w.x1 : w.y1) * KS - e, (v ? w.x2 : w.y2) * KS + e});
      }
    for (auto c : out.cuts)
      for (int l : {c.k - 1, c.k})
        if (l >= 0 && l < NL && rule::minimumOverlap(l)) {
          int cross = LI[l].vert ? c.x : c.y, along = LI[l].vert ? c.y : c.x;
          rows[{l, cross}].push_back({along - LI[l].pad, along + LI[l].pad});
        }
    for (auto &[key, spans] : rows) {
      auto [l, t] = key;
      sort(spans.begin(), spans.end());
      vector<pair<int, int>> merged;
      for (auto sp : spans)
        if (!merged.empty() && sp.first <= merged.back().second)
          merged.back().second = max(merged.back().second, sp.second);
        else
          merged.push_back(sp);
      for (auto [lo, hi] : merged)
        for (auto m : metal)
          if (m.l == l && m.owner != 1 && m.physical && abs(m.t - t) == rule::pitch[l] * KS &&
              rule::shortOverlap(l, lo, hi, m.lo, m.hi))
            bad.insert({l, t, m.t, m.lo, m.hi});
    }
    return bad;
  };
  const auto flushBefore = flushErrors(state());
  const auto runsBefore = shortRuns(state());
  int defaults = fitV5Ends();
  if (!fitOnly && defaults != 1) {
    cerr << argv[1] << ": expected the one cva6 default landing, fitV5Ends left " << defaults << "\n";
    return 1;
  }
  auto inWindow = [&](int x1, int y1, int x2, int y2) {
    return x1 >= window[0] && y1 >= window[1] && x2 <= window[2] && y2 <= window[3];
  };
  const Net fitted = state();
  const int floating = floatingConductors(0, fitted);
  const auto shipped = emission(fitted, 0);
  refitLandings(closeLandings());
  int left = unfittedLandings();
  auto after = physicalErrors(0, layouts[0], board);
  after.merge(windowErrors(0, layouts[0], board));
  bool clean = includes(before.begin(), before.end(), after.begin(), after.end());
  const Net repaired = state();
  int stranded = floatingConductors(0, repaired) - floating, spaced = 0, outside = 0, doubled = 0;
  for (auto e : flushErrors(repaired))
    if (!flushBefore.count(e)) {
      ++doubled;
      cerr << argv[1] << ": flush V5 at " << e.second << " " << e.first << " not alone at its M6 polygon's end\n";
    }
  int short_ = 0;
  for (auto r : shortRuns(repaired))
    if (!runsBefore.count(r)) {
      ++short_;
      cerr << argv[1] << ": layer " << r[0] << " track " << r[1] / KS << " runs beside other metal on track " << r[2] / KS
           << " [" << r[3] / KS << ", " << r[4] / KS << "] for less than the minimum parallel run\n";
    }
  for (auto g : pinGaps(repaired))
    if (!gaps.count(g)) {
      ++spaced;
      cerr << argv[1] << ": M6 at row " << get<0>(g) << " [" << get<1>(g) << ", " << get<2>(g) << "] " << get<3>(g)
           << " nm from its pin\n";
    }
  // Every changed wire and cut stays within the captured window, where the
  // case holds the neighbors. A wire that keeps a shipped wire's span and
  // differs from it only inside the window (a long lead extended at its
  // in-window end) changes nothing outside.
  auto routed = emission(repaired, 0);
  for (auto w : routed.wires)
    if (none_of(shipped.wires.begin(), shipped.wires.end(), [&](Wire o) {
          if (o.layer != w.layer || (o.x1 == o.x2) != (w.x1 == w.x2) || (w.x1 == w.x2 ? o.x1 != w.x1 : o.y1 != w.y1))
            return false;
          bool first = o.x1 == w.x1 && o.y1 == w.y1, second = o.x2 == w.x2 && o.y2 == w.y2;
          return (first || inWindow(min(o.x1, w.x1), min(o.y1, w.y1), max(o.x1, w.x1), max(o.y1, w.y1))) &&
                 (second || inWindow(min(o.x2, w.x2), min(o.y2, w.y2), max(o.x2, w.x2), max(o.y2, w.y2)));
        }) &&
        !inWindow(w.x1, w.y1, w.x2, w.y2))
      ++outside;
  for (auto c : routed.cuts)
    if (none_of(shipped.cuts.begin(), shipped.cuts.end(), [&](Via o) { return key(o) == key(c); }) &&
        !inWindow(c.y / KS, c.x / KS, c.y / KS, c.x / KS))
      ++outside;
  // The trees closure leaves, before the board exports them.
  uint64_t digest = 1469598103934665603ull;
  auto mix = [&](long long v) { digest = (digest ^ uint64_t(v)) * 1099511628211ull; };
  for (const auto &t : layouts) {
    for (auto r : t.runs)
      mix(r.L), mix(r.t), mix(r.a), mix(r.b);
    for (auto c : t.cuts)
      mix(c.k), mix(c.x), mix(c.y), mix(int(c.form));
    mix(-1);
  }
  exportBoard();
  bool joined = terminalsJoined(0, NETS[0]);
  if (fitOnly)
    left = 0;
  if (left || !clean || !joined || stranded > 0 || spaced || outside || doubled || short_) {
    cerr << argv[1] << ": " << left << " unfitted V5, " << doubled << " flush V5 off a polygon end, " << short_
         << " short parallel runs beside other metal, "
         << (clean ? "no" : "new") << " rule errors, "
         << (joined ? "joined" : "disconnected") << ", " << max(stranded, 0) << " new floating conductors, " << spaced
         << " new M6 pin gaps, " << outside << " changes outside the captured window\n";
    return 1;
  }
  cout << "v5-closure digest " << hex << digest << dec << "\n";
  if (fitOnly)
    cout << "v5-closure " << net.name << ": no M6 end moves within M6.S.2 of the net's pin; joined, no new rule errors\n";
  else
    cout << "v5-closure " << net.name << ": the default landing lands flush; net joined, no new rule errors\n";
}
