// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "../technology.hpp"
#include "brx/io/board_input.hpp"
#include <cassert>
using namespace brx::io;

int main(int argc, char **argv) {
  loadTechnology();
  assert(argc > 1);
  Design d;
  d.width = d.height = 6000;
  for (int l = 0; l < NL; ++l) {
    if (!l) {
      for (int row : {45, 81, 117, 153, 189, 225, 270})
        d.tracks.push_back({"Y", "M2", row, 22, 270});
    } else {
      int pitch = rule::pitch[l];
      d.tracks.push_back({LI[l].vert ? "Y" : "X", LI[l].name, pitch / 4, 6000 / pitch, pitch});
    }
  }
  installTracks(d);
  auto direct = accessPoints({{"M2", 14, 36, 26, 54}});
  assert(direct.size() == 1 && direct[0].via == 2 && direct[0].x == 45 * KS);
  // A wide M2 pin goes through the enclosed-via path to preserve RECTONLY.
  assert(accessPoints({{"M2", 14, 32, 26, 100}}).empty());
  for (int f = 1; f < argc; ++f) {
    Library lib;
    readLef(argv[f], lib);
    int checked = 0, missing = 0;
    for (auto &[name, m] : lib.masters)
      for (const string orientation : {"N", "FS", "FN", "S"}) {
        for (auto &pin : m.pins) {
          if (pin.use == "POWER" || pin.use == "GROUND")
            continue;
          vector<Shape> placed;
          for (auto r : pin.shapes)
            placed.push_back(place(r, orientation, {1080, 1080}, m.width, m.height));
          ++checked;
          if (accessPoints(placed).empty()) {
            cerr << name << "/" << pin.name << " " << orientation << "\n";
            ++missing;
          }
        }
      }
    cout << argv[f] << " masters " << lib.masters.size() << " pin/orientations " << checked << " missing "
         << missing << "\n";
    if (missing)
      return 1;
  }
}
