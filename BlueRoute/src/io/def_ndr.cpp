// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/io/reader.hpp"
#include <algorithm>

namespace brx::io {
void readNdr(Reader &r, Design &d, const Library &lib) {
  string name = r.take();
  if (!d.rules.emplace(name, "").second)
    r.error("duplicate NDR " + name);
  string &unsupported = d.rules.at(name);
  while (!r.accept(";")) {
    r.expect("+");
    string key = r.take();
    if (key == "LAYER") {
      string layer = r.take();
      auto it = lib.layers.find(layer);
      if (it == lib.layers.end())
        r.error("unknown NDR layer " + layer);
      r.expect("WIDTH");
      int width = r.integer();
      if (width <= 0)
        r.error("invalid NDR width in " + name);
      bool signal = layer.size() == 2 && layer[0] == 'M' && layer[1] >= '1' && layer[1] <= '7';
      if (signal && width != it->second.width)
        unsupported = "wire width";
      while (r.peek() != "+" && r.peek() != ";") {
        string field = r.take();
        int value = r.integer();
        if (value < 0)
          r.error("negative NDR " + field + " in " + name);
        if (field == "SPACING") {
          d.maxSpacing = std::max(d.maxSpacing, value);
          if (signal && value > 2 * width)
            unsupported = "spacing";
        } else if (field == "DIAGWIDTH" || field == "WIREEXT") {
          if (signal)
            unsupported = field;
        } else
          r.error("unknown NDR field " + field);
      }
    } else if (key == "PROPERTY") {
      while (r.peek() != "+" && r.peek() != ";")
        r.take();
    } else if (key == "VIARULE" || key == "VIA") {
      unsupported = key;
      r.take();
    } else if (key == "MINCUTS") {
      unsupported = key;
      r.take();
      r.integer();
    } else if (key == "HARDSPACING")
      unsupported = key;
    else
      r.error("unsupported NDR attribute " + key + " in " + name);
  }
}
} // namespace brx::io
