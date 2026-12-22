// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/physical.hpp"
#include "brx/io/macro_access.hpp"
#include "brx/pipeline.hpp"
#include <unistd.h>

Emission emission(const Net &N) {
  // merge intervals per (layer, track)
  map<pair<int, int>, vector<pair<int, int>>> byT;
  for (const Seg &s : N.segs)
    byT[{s.L, s.t}].push_back({s.a - LI[s.L].pad, s.b + LI[s.L].pad});
  for (auto s : N.accessLandings)
    byT[{s.L, s.t}].push_back({s.a - LI[s.L].pad, s.b + LI[s.L].pad});
  Emission result;
  for (auto &kv : byT) {
    int L = kv.first.first, t = kv.first.second;
    auto &v = kv.second;
    sort(v.begin(), v.end());
    int S = LI[L].S, ext = LI[L].ext, pad = LI[L].pad;
    size_t i = 0;
    while (i < v.size()) {
      int lo = v[i].first, hi = v[i].second;
      size_t j = i + 1;
      while (j < v.size() && v[j].first < hi + S) {
        hi = max(hi, v[j].second);
        j++;
      }
      i = j;
      if (hi - lo == 2 * pad)
        continue; // a bare via pad
      int a = lo + ext, b = hi - ext;
      // internal (X, Y) -> output (Y/KS, X/KS)
      if (LI[L].vert)
        result.wires.push_back({L, a / KS, t / KS, b / KS, t / KS});
      else
        result.wires.push_back({L, t / KS, a / KS, t / KS, b / KS});
    }
  }
  if (!N.leads.empty()) {
    // Private leads and movable routes can enter the same conductor from
    // opposite sides. Serialize each touching collinear union once, including
    // the newly fitted macro landing, so extraction sees a single wire.
    map<pair<int, int>, vector<pair<int, int>>> spans;
    for (auto w : result.wires) {
      bool h = LI[w.layer].vert;
      spans[{w.layer, h ? w.y1 : w.x1}].emplace_back(h ? w.x1 : w.y1, h ? w.x2 : w.y2);
    }
    for (auto s : N.leads)
      spans[{s.L, s.t / KS}].emplace_back(s.a / KS, s.b / KS);
    result.wires.clear();
    for (auto &[key, ranges] : spans) {
      auto [l, tr] = key;
      int width = 2 * LI[l].ext / KS;
      sort(ranges.begin(), ranges.end());
      for (size_t i = 0; i < ranges.size();) {
        auto [a, b] = ranges[i++];
        while (i < ranges.size() && ranges[i].first <= b + width)
          b = max(b, ranges[i++].second);
        result.wires.push_back(LI[l].vert ? Wire{l, a, tr, b, tr} : Wire{l, tr, a, tr, b});
      }
    }
  }
  result.cuts = N.leadCuts;
  result.cuts.insert(result.cuts.end(), N.vias.begin(), N.vias.end());
  return result;
}

static string defRoute(int id, const brx::io::Document &doc) {
  string out;
  char buf[256];
  bool first = true;
  auto item = [&](const char *txt) {
    out += first ? "\n  + ROUTED " : "\n    NEW ";
    out += txt;
    first = false;
  };
  const auto geom = emission(NETS[id]);
  // A wire may traverse several same-net M2 terminals. Extraction assigns
  // terminals to path vertices, so give every direct contact its own vertex.
  map<int, set<int>> contacts;
  for (const auto &pin : pinGeometry[id]) {
    const auto &r = pin.rect;
    if (r.layer != 1)
      continue;
    for (int row = trackCeil(0, r.y1 * KS); onTrack(0, row) && row <= r.y2 * KS;
         row = trackStep(0, row, 1))
      contacts[row / KS].insert(r.x1 + (r.x2 - r.x1) / 2);
  }
  for (auto w : geom.wires) {
    snprintf(buf, sizeof buf, "%s ( %d %d )", LI[w.layer].name, w.x1, w.y1);
    item(buf);
    auto points = contacts.find(w.y1);
    if (!w.layer && points != contacts.end())
      for (auto x = points->second.upper_bound(w.x1); x != points->second.end() && *x < w.x2; ++x) {
        snprintf(buf, sizeof buf, " ( %d %d )", *x, w.y1);
        out += buf;
      }
    snprintf(buf, sizeof buf, " ( %d %d )", w.x2, w.y2);
    out += buf;
  }
  for (auto v : geom.cuts) {
    snprintf(buf, sizeof buf, "%s ( %d %d ) %s", CI[v.k].bot, v.y / KS, v.x / KS,
             v.form == ViaForm::standard ? CI[v.k].name : doc.viaNames.at(int(v.form)).c_str());
    item(buf);
  }
  return out;
}
void writeDef(brx::io::Document &doc, const string &outDef) {
  double t0 = now();
  brx::io::declareUsedVias(doc);
  if (doc.ends.size() != NETS.size())
    throw runtime_error("DEF net count mismatch");
  // Nets serialize independently; concatenation keeps the original order.
  vector<string> routes(NETS.size());
#pragma omp parallel for schedule(dynamic, 256)
  for (size_t i = 0; i < NETS.size(); ++i)
    routes[i] = defRoute(i, doc);
  size_t total = doc.text.size() + NETS.size();
  for (const auto &r : routes)
    total += r.size();
  string out;
  out.reserve(total);
  size_t cursor = 0;
  for (size_t i = 0; i < NETS.size(); ++i) {
    size_t semi = doc.ends[i];
    out.append(doc.text, cursor, semi - cursor);
    out += routes[i];
    string().swap(routes[i]);
    out += ' ';
    cursor = semi;
  }
  out.append(doc.text, cursor, string::npos);
  string temporary = outDef + ".XXXXXX";
  int fd = mkstemp(temporary.data());
  if (fd < 0)
    throw system_error(errno, generic_category(), outDef);
  FILE *stream = fdopen(fd, "wb");
  if (!stream) {
    int error = errno;
    close(fd);
    unlink(temporary.c_str());
    throw system_error(error, generic_category(), temporary);
  }
  bool complete = fwrite(out.data(), 1, out.size(), stream) == out.size();
  if (fclose(stream) || !complete || rename(temporary.c_str(), outDef.c_str())) {
    int error = errno;
    unlink(temporary.c_str());
    throw system_error(error, generic_category(), outDef);
  }
  cerr << "[time] writeDef " << fixed << setprecision(3) << now() - t0 << " s\n";
}
