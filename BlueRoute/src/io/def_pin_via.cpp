// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/io/macro_access.hpp"

namespace brx::io {
void prepareViaNames(const Design &d, const Library &lib, Document &doc) {
  doc.viaInsert = d.viaInsert;
  doc.viaCountOffset = d.viaCountOffset;
  doc.viaCountLength = d.viaCountLength;
  doc.viaEntries = d.viaEntries;
  doc.viaCount = d.vias.size();
  const array<string, 4> base{"", "BRX_V3_M4_PIN", "BRX_V5_LEFT", "BRX_V5_RIGHT"};
  for (unsigned j = 1; j < base.size(); ++j) {
    string name = base[j];
    for (unsigned i = 1; d.vias.count(name) || lib.vias.count(name); ++i)
      name = base[j] + "_" + to_string(i);
    doc.viaNames[j] = name;
  }
  doc.viaNames[int(ViaForm::alternatePin)] = ALT.name;
  if (!ALT.generated.empty())
    for (unsigned i = 1; d.vias.count(doc.viaNames[4]) || lib.vias.count(doc.viaNames[4]); ++i)
      doc.viaNames[4] = ALT.name + "_" + to_string(i);
  for (int k = 0; k < NL; ++k)
    if (!generatedVia[k].empty()) {
      string name = CI[k].name;
      for (unsigned i = 1; d.vias.count(name) || lib.vias.count(name); ++i)
        name = CI[k].name + "_" + to_string(i);
      CI[k].name = name;
    }
}
void declareUsedVias(Document &doc) {
  set<ViaForm> used;
  set<int> generated;
  vector<Via> routed;
  for (const auto &net : NETS) {
    routed = net.vias;
    applyPinCutForms(net, routed);
    for (const vector<Via> *cuts : {const_cast<const vector<Via> *>(&routed), &net.leadCuts})
      for (auto v : *cuts)
        if (v.form == ViaForm::alternatePin) {
          if (!ALT.generated.empty())
            used.insert(v.form);
        } else if (v.form != ViaForm::standard)
          used.insert(v.form);
        else if (!generatedVia[v.k].empty())
          generated.insert(v.k);
  }
  if (used.empty() && generated.empty())
    return;
  // Rectangles in routing axes, written in DEF axes.
  auto rect = [](const string &layer, int x1, int y1, int x2, int y2) {
    if (TRANSPOSED) {
      swap(x1, y1);
      swap(x2, y2);
    }
    return " + RECT " + layer + " ( " + to_string(x1) + " " + to_string(y1) + " ) ( " + to_string(x2) + " " +
           to_string(y2) + " )";
  };
  string entries;
  for (int k : generated)
    entries += "- " + CI[k].name + generatedVia[k] + " ;\n";
  for (auto form : used) {
    entries += "- " + doc.viaNames.at(int(form));
    if (form == ViaForm::alternatePin) {
      entries += ALT.generated + " ;\n";
      continue;
    }
    if (form == ViaForm::enclosedM4) {
      // The cut joining routing layers 1 and 2 with a square upper pad of the
      // upper layer's width (macro pins on layer 2).
      int h1 = rule::halfWidth[1], p1 = rule::lowerPad[2], h2 = rule::halfWidth[2];
      entries += rect(LI[1].name, -h1, -p1, h1, p1) + rect(cutLayerName[2], -cutHalfX[2], -cutHalfY[2],
                                                            cutHalfX[2], cutHalfY[2]) +
                 rect(LI[2].name, -h2, -h2, h2, h2) + " ;\n";
    } else {
      // The FLUSH cut with its upper landing flush with one side of the cut.
      int k = FLUSH, lower = rule::halfWidth[k - 1], pad = rule::lowerPad[k], upper = rule::halfWidth[k];
      int cx = cutHalfX[k], cy = cutHalfY[k], reach = 2 * rule::upperPad[k] - cx;
      entries += rect(LI[k - 1].name, -lower, -pad, lower, pad) + rect(cutLayerName[k], -cx, -cy, cx, cy);
      entries += form == ViaForm::leftM6 ? rect(LI[k].name, -cx, -upper, reach, upper)
                                         : rect(LI[k].name, -reach, -upper, cx, upper);
      entries += " ;\n";
    }
  }
  auto replace = [&](size_t pos, size_t count, const string &value) {
    doc.text.replace(pos, count, value);
    for (auto &end : doc.ends)
      if (end >= pos)
        end = end - count + value.size();
  };
  if (doc.viaCountLength) {
    replace(doc.viaEntries, 0, entries);
    replace(doc.viaCountOffset, doc.viaCountLength, to_string(doc.viaCount + used.size() + generated.size()));
  } else
    replace(doc.viaInsert, 0,
            "VIAS " + to_string(used.size() + generated.size()) + " ;\n" + entries + "END VIAS\n");
}
} // namespace brx::io
