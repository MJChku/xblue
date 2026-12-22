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
}
void declareUsedVias(Document &doc) {
  set<ViaForm> used;
  for (const auto &net : NETS)
    for (const auto *cuts : {&net.vias, &net.leadCuts})
      for (auto v : *cuts)
        if (v.form != ViaForm::standard)
          used.insert(v.form);
  if (used.empty())
    return;
  string entries;
  for (auto form : used) {
    entries += "- " + doc.viaNames.at(int(form));
    if (form == ViaForm::enclosedM4)
      entries +=
          " + RECT M3 ( -9 -17 ) ( 9 17 ) + RECT V3 ( -9 -12 ) ( 9 12 ) + RECT M4 ( -12 -12 ) ( 12 12 ) ;\n";
    else {
      entries += " + RECT M5 ( -12 -27 ) ( 12 27 ) + RECT V5 ( -12 -16 ) ( 12 16 ) + RECT M6 ";
      entries += form == ViaForm::leftM6 ? "( -12 -16 ) ( 34 16 ) ;\n" : "( -34 -16 ) ( 12 16 ) ;\n";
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
    replace(doc.viaCountOffset, doc.viaCountLength, to_string(doc.viaCount + used.size()));
  } else
    replace(doc.viaInsert, 0, "VIAS " + to_string(used.size()) + " ;\n" + entries + "END VIAS\n");
}
} // namespace brx::io
