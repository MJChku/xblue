// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/io/reader.hpp"
namespace brx::io {
void readLef(const string &path, Library &lib) {
  const string text = readText(path);
  Reader r(text, path);
  while (!r.eof()) {
    // LEF keywords are not case sensitive ("Via" in some technology files).
    string key = r.take();
    for (char &ch : key)
      ch = char(std::toupper((unsigned char)ch));
    if (key == "MACRO")
      readMacro(r, lib);
    else if (key == "LAYER")
      readLayer(r, lib);
    else if (key == "VIA")
      readVia(r, lib);
    else if (key == "VIARULE") {
      string name = r.take();
      lib.viaRules.insert(name);
      if (!r.accept("GENERATE")) {
        r.end(name);
        continue;
      }
      r.accept("DEFAULT");
      Library::GenerateRule rule{name, {}, {}};
      string layer;
      while (!r.accept("END")) {
        string k = r.take();
        if (k == "LAYER") {
          layer = r.take();
          r.expect(";");
        } else if (k == "ENCLOSURE") {
          int a = r.nm(), b = r.nm();
          r.expect(";");
          rule.enclosures.push_back({layer, {a, b}});
        } else if (k == "RECT") {
          rule.cut = {layer, r.nm(), r.nm(), r.nm(), r.nm()};
          r.expect(";");
        } else
          r.statement(); // SPACING, WIDTH, RESISTANCE: single-cut use needs none
      }
      r.expect(name);
      if (rule.enclosures.size() == 2 && !rule.cut.layer.empty())
        lib.generateRules.push_back(rule);
    } else if (key == "SITE") {
      string name = r.take();
      r.end(name);
    } else if (key == "PROPERTYDEFINITIONS")
      r.end(key);
    else if (key == "SPACING") {
      // Library spacing block: SAMENET layer pairs, checked with the technology.
      while (!r.accept("END")) {
        string where = r.file() + ":" + std::to_string(r.lineNumber());
        vector<string> words{r.take()};
        while (!r.accept(";"))
          words.push_back(r.take());
        lib.spacing.push_back({words, where});
      }
      r.expect("SPACING");
    }
    else if (key == "UNITS") {
      while (!r.accept("END")) {
        // Lengths are read in microns and converted to the DEF's units. The
        // first DATABASE MICRONS sets OpenDB's units (lefin.cpp:1890).
        if (r.accept("DATABASE")) {
          r.expect("MICRONS");
          int n = r.integer();
          r.expect(";");
          if (!lib.databaseMicrons)
            lib.databaseMicrons = n;
        } else
          r.statement();
      }
      r.expect(key);
    } else if (key == "END") {
      r.expect("LIBRARY");
      if (!r.eof())
        r.error("data after END LIBRARY");
    } else if (key == "MANUFACTURINGGRID") {
      lib.manufacturingGrid = r.nm();
      r.expect(";");
    } else if (key == "VERSION" || key == "BUSBITCHARS" || key == "DIVIDERCHAR" ||
               key == "CLEARANCEMEASURE" || key == "USEMINSPACING" ||
               key == "NAMESCASESENSITIVE")
      r.statement();
    else
      r.error("unsupported LEF construct " + key);
  }
}
} // namespace brx::io
