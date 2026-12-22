// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/io/reader.hpp"
namespace brx::io {
void readLef(const string &path, Library &lib) {
  const string text = readText(path);
  Reader r(text, path);
  while (!r.eof()) {
    string key = r.take();
    if (key == "MACRO")
      readMacro(r, lib);
    else if (key == "LAYER")
      readLayer(r, lib);
    else if (key == "VIA")
      readVia(r, lib);
    else if (key == "SITE" || key == "VIARULE") {
      string name = r.take();
      if (key == "VIARULE")
        lib.viaRules.insert(name);
      r.end(name);
    } else if (key == "PROPERTYDEFINITIONS")
      r.end(key);
    else if (key == "UNITS") {
      while (!r.accept("END")) {
        if (r.accept("DATABASE")) {
          r.expect("MICRONS");
          if (r.integer() != 1000)
            r.error("expected 1000 LEF DBU/um");
        }
        r.statement();
      }
      r.expect(key);
    } else if (key == "END") {
      r.expect("LIBRARY");
      if (!r.eof())
        r.error("data after END LIBRARY");
    } else if (key == "VERSION" || key == "BUSBITCHARS" || key == "DIVIDERCHAR" ||
               key == "CLEARANCEMEASURE" || key == "USEMINSPACING" || key == "MANUFACTURINGGRID" ||
               key == "NAMESCASESENSITIVE")
      r.statement();
    else
      r.error("unsupported LEF construct " + key);
  }
}
} // namespace brx::io
