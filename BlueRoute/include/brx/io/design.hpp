// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include <array>
#include <map>
#include <set>
#include <string>
#include <vector>

namespace brx::io {
using std::string;
using std::vector;
struct Point {
  int x = 0, y = 0;
};
struct Shape {
  string layer;
  int x1, y1, x2, y2;
  int clearance = 0;
};
struct Pin {
  string name, direction, use;
  vector<Shape> shapes;
};
struct Master {
  bool block = false;
  int width = 0, height = 0;
  vector<Pin> pins;
  vector<Shape> obs;
  const Pin &pin(const string &) const;
};
struct Layer {
  string type, direction;
  int width = 0, pitch = 0;
};
struct Library {
  std::map<string, Layer> layers;
  std::set<string> viaRules;
  std::map<string, vector<Shape>> vias;
  std::map<string, Master> masters;
};
struct Component {
  string name, master, orient;
  Point at;
};
struct Port {
  string name, net, direction;
  vector<Shape> shapes;
};
struct Track {
  string axis, layer;
  int start, count, step;
};
struct Signal {
  string name, ndr;
  vector<std::pair<string, string>> terms;
  size_t semicolon = 0;
};
// `count` copies of `first`, each shifted by `step` from the previous one.
// Power-grid via arrays place millions of identical cuts in a few rows.
struct CutRun {
  Shape first;
  int count = 1;
  Point step;
};
// Shapes of a via definition placed in special nets: metal rectangles in
// definition order, cuts as runs, and its distinct routing layers.
struct ViaGeometry {
  vector<Shape> metal;
  vector<CutRun> cuts;
  std::set<string> metals;
};
struct Design {
  string text;
  int width = 0, height = 0, maxSpacing = 2000, units = 0;
  std::array<int, 2> gcellPitch{}, gcellOrigin{}; // DEF X and Y axes, in nm
  size_t viaInsert = string::npos, viaCountOffset = 0, viaCountLength = 0, viaEntries = 0;
  vector<Track> tracks;
  vector<Component> cells;
  vector<Port> ports;
  vector<Signal> nets;
  vector<Shape> fixed;     // fixed metal and obstructions, in DEF order
  vector<CutRun> fixedCuts; // cut shapes of special-net vias
  std::map<string, ViaGeometry> viaGeometry; // each via definition placed in special nets
  std::map<string, vector<Shape>> vias;
  std::map<string, string> rules; // Empty reason means supported on routed signal nets.
  std::set<string> specialNets;
};
struct Document {
  string text;
  std::array<string, 4> viaNames;
  size_t viaInsert = 0, viaCountOffset = 0, viaCountLength = 0, viaEntries = 0, viaCount = 0;
  vector<size_t> ends;
};
string readText(const string &path);
void readLef(const string &, Library &);
void validateTech(const Library &);
Design readDef(const string &, const Library &);
Document load(const vector<string> &lefs, const string &def);
Shape place(Shape shape, const string &orient, Point at, int width = 0, int height = 0);
vector<Shape> polygon(const string &layer, const vector<Point> &points);
} // namespace brx::io
