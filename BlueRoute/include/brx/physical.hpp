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
  vector<Wire> jogWires;     // wrong-way jogs as default-width wires (no grid rounding)
  vector<Rectangle> patches; // routing layer, output axes: fill on same-net metal; carries no connectivity
};
inline vector<vector<PinShape>> pinGeometry;
Emission emission(const Net &, int id = -1);
// Maximal conductor centerlines and their physical terminal-component identifiers.
struct ComponentRun {
  Seg run;
  int group;
};
vector<ComponentRun> componentRuns(int id, const Net &net);
struct MissingPinCuts : std::runtime_error {
  using runtime_error::runtime_error;
  std::map<int, std::map<int, string>> contacts;
};
vector<int> uncontactedPins(int id, const Net &net);
vector<int> terminalGroups(int id, const Net &net);
// Terminals joined only by RECT metal (fill, or jog area off its attached wire).
bool rectDependent(int id, const Net &net);
bool terminalsJoined(int id, const Net &net);
// Emitted conductor components (wires and cut plates, joined through
// terminal and lead metal) that reach no terminal.
int floatingConductors(int id, const Net &net);
void auditLayout(bool final = false);
