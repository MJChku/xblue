// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/physical.hpp"
#include "brx/pipeline.hpp"
#include <unistd.h>

Emission emission(const Net &N) {
  // merge intervals per (layer, track)
  map<pair<int, int>, vector<pair<int, int>>> byT;
  for (const Seg &s : N.segs)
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
  for (const Via &v : N.vias) {
    if (v.k == 0) {
      // access on an M2 pin shape (VIA23 candidate): the pin itself is the M2 landing, no VIA12
      bool skip = false;
      for (const Term &T : N.terms)
        if (T.ioL < 0 && T.chosen >= 0 && T.acc[T.chosen].x == v.x && T.acc[T.chosen].y == v.y &&
            T.acc[T.chosen].via == 2)
          skip = true;
      if (skip)
        continue;
    }
    result.cuts.push_back(v);
  }
  return result;
}

static string defRoute(const Net &net) {
  string out;
  char buf[256];
  bool first = true;
  auto item = [&](const char *txt) {
    out += first ? "\n  + ROUTED " : "\n    NEW ";
    out += txt;
    first = false;
  };
  const auto geom = emission(net);
  for (auto w : geom.wires) {
    snprintf(buf, sizeof buf, "%s ( %d %d ) ( %d %d )", LI[w.layer].name, w.x1, w.y1, w.x2, w.y2);
    item(buf);
  }
  for (auto v : geom.cuts) {
    snprintf(buf, sizeof buf, "%s ( %d %d ) %s", CI[v.k].bot, v.y / KS, v.x / KS, CI[v.k].name);
    item(buf);
  }
  return out;
}
void writeDef(const brx::io::Document &doc, const string &outDef) {
  if (doc.ends.size() != NETS.size())
    throw runtime_error("DEF net count mismatch");
  string out;
  out.reserve(doc.text.size() * 3);
  size_t cursor = 0;
  for (size_t i = 0; i < NETS.size(); ++i) {
    size_t semi = doc.ends[i];
    out.append(doc.text, cursor, semi - cursor);
    out += defRoute(NETS[i]);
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
}
