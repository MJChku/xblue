// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/layout.hpp"

// Physical geometry in DEF axes and unscaled nm. Layers are M1=0 .. M7=6.
struct Rectangle {
  int layer, x1, y1, x2, y2;
};
struct PinShape {
  Rectangle rect;
  int terminal;
};
struct Wire {
  int layer, x1, y1, x2, y2;
};
struct Emission {
  vector<Wire> wires;
  vector<Via> cuts;
};
inline vector<vector<PinShape>> pinGeometry;
Emission emission(const Net &);
// Maximal conductor centerlines and their physical terminal-component identifiers.
struct ComponentRun {
  Seg run;
  int group;
};
vector<ComponentRun> componentRuns(int id, const Net &net);
vector<int> terminalGroups(int id, const Net &net);
bool terminalsJoined(int id, const Net &net);
void auditLayout();
