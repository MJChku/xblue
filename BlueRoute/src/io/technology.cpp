// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/io/technology.hpp"
#include "brx/construction_policy.hpp"
#include "brx/tech.hpp"
#include "brx/io/reader.hpp"
#include <cmath>
#include <fstream>

// The routing stack, its rules and default vias come from the technology LEF.
// Every statement of a layer in use is either modeled, has no effect on the
// geometry brx emits (electrical, antenna, density and track-generation
// data, or a constraint its default-width rectangles satisfy by
// construction), or stops the run with an error naming the rule and layer.
namespace brx::io {
namespace {
[[noreturn]] void fail(const string &message) { throw std::runtime_error(message); }
string text(const Clause &c) {
  string out;
  for (auto &w : c.words)
    out += (out.empty() ? "" : " ") + w;
  return out;
}
[[noreturn]] void unsupported(const string &layer, const Clause &c, const string &why = "") {
  fail("unsupported LEF rule on " + layer + " (" + c.where + "): " + text(c) + (why.empty() ? "" : " -- " + why));
}
double micron(const string &layer, const Clause &c, size_t i) {
  if (i >= c.words.size())
    unsupported(layer, c, "missing value");
  const string &w = c.words[i];
  char *end = nullptr;
  double v = std::strtod(w.c_str(), &end);
  if (w.empty() || *end || !std::isfinite(v))
    unsupported(layer, c, "invalid number " + w);
  return v;
}
// Rule values convert like the checker's reader: lround(um x DBU/um).
int dbu(double um) { return int(std::lround(um * dbuPerMicron)); }
// A deck rule given in nanometres.
int deckNm(double nm) { return int(std::lround(nm * dbuPerMicron / 1000.0)); }
bool has(const Clause &c, const string &word) { return std::find(c.words.begin(), c.words.end(), word) != c.words.end(); }

// Statements that do not constrain the shapes or spacing of routed metal.
const std::set<string> inert{
    "OFFSET", "RESISTANCE", "CAPACITANCE", "EDGECAPACITANCE", "THICKNESS", "HEIGHT", "WIREEXTENSION",
    "MINIMUMDENSITY", "MAXIMUMDENSITY", "DENSITYCHECKWINDOW", "DENSITYCHECKSTEP", "FILLACTIVESPACING",
    "ACCURRENTDENSITY", "DCCURRENTDENSITY", "ANTENNAMODEL", "ANTENNAAREARATIO", "ANTENNADIFFAREARATIO",
    "ANTENNACUMAREARATIO", "ANTENNACUMDIFFAREARATIO", "ANTENNAAREAFACTOR", "ANTENNASIDEAREARATIO",
    "ANTENNADIFFSIDEAREARATIO", "ANTENNACUMSIDEAREARATIO", "ANTENNACUMDIFFSIDEAREARATIO",
    "ANTENNASIDEAREAFACTOR", "ANTENNACUMROUTINGPLUSCUT", "ANTENNAGATEPLUSDIFF", "ANTENNAAREAMINUSDIFF",
    "ANTENNAAREADIFFREDUCEPWL"};

struct Metal {
  string name;
  bool horizontal = false;
  int width = 0, pitch = 0, spacing = 0;
  double widthMicrons = 0;
  vector<std::pair<int, int>> rows; // (minimum width, spacing) for wide shapes
  bool wideTable = false;
  long long area = 0;
  int minSize = 0;
  int eolWidth = 0, eolSpace = 0, endToEnd = 0;
  int keepoutWidth = 0, keepoutBackward = 0, keepoutSide = 0, keepoutForward = 0;
  int corner = 0;
  // LEF58_RECTONLY, LEF58_RIGHTWAYONGRIDONLY and LEF58_WIDTHTABLE: shapes
  // that rule out a wrong-way jog wider than the wire.
  bool rectOnly = false, rightWayOnly = false, widthTable = false;
  bool enclosedArea = false; // MINENCLOSEDAREA
  int minimumCutWidth = 0;   // MINIMUMCUT n WIDTH w, n > 1
  vector<string> problems; // unsupported rules, for the default range
};
struct Cut {
  string name;
  int spacing = 0;
  // SPACING s ADJACENTCUTS n WITHIN d
  int plainSpacing = 0, adjacentSpacing = 0, adjacentCount = 0, adjacentWithin = 0;
  // LEF58_ENCLOSURE clauses of the default cut class
  int plainEnclosures = 0, eolEnclosures = 0, sidedEnclosures = 0;
  // LEF58_EOLENCLOSURE eolWidth overhang: a cut at the end of a narrower
  // wire is enclosed that far beyond it on either metal.
  vector<std::pair<int, int>> lineEndEnclosures;
  vector<string> problems;
};

Metal readMetal(const string &name, const Layer &l) {
  Metal m;
  m.name = name;
  m.width = l.width;
  m.widthMicrons = l.widthMicrons;
  m.pitch = l.pitch;
  if (l.direction != "HORIZONTAL" && l.direction != "VERTICAL")
    fail("routing layer " + name + " has no preferred DIRECTION");
  m.horizontal = l.direction == "HORIZONTAL";
  if (m.width <= 0 || m.pitch <= 0)
    fail("routing layer " + name + " needs WIDTH and PITCH");
  auto problem = [&](const Clause &c, const string &why = "") {
    m.problems.push_back(text(c) + " (" + c.where + ")" + (why.empty() ? "" : " -- " + why));
  };
  int prlSpacing = 0;
  for (const auto &c : l.rules)
    try {
    const auto &w = c.words;
    const string &key = w[0];
    if (inert.count(key))
      continue;
    if (key == "AREA")
      m.area = std::llround(micron(name, c, 1) * dbuPerMicron * dbuPerMicron);
    else if (key == "MINIMUMCUT" && w.size() == 4 && w[2] == "WIDTH") {
      int width = dbu(micron(name, c, 3));
      if (std::atoi(w[1].c_str()) > 1 && (!m.minimumCutWidth || width < m.minimumCutWidth))
        m.minimumCutWidth = width;
    } else if (key == "MINENCLOSEDAREA")
      m.enclosedArea = true; // checked against the landing geometry in buildTechnology
    else if (key == "MINSIZE") {
      for (size_t i = 1; i + 1 < w.size(); i += 2) {
        int a = dbu(micron(name, c, i)), b = dbu(micron(name, c, i + 1));
        if (std::min(a, b) <= m.width)
          m.minSize = std::max(m.minSize, std::max(a, b));
      }
    } else if (key == "MINWIDTH") {
      if (dbu(micron(name, c, 1)) > m.width)
        problem(c, "MINWIDTH exceeds the default width");
    } else if (key == "MAXWIDTH") {
      if (dbu(micron(name, c, 1)) < m.width)
        problem(c, "MAXWIDTH below the default width");
    } else if (key == "SPACING" && w.size() == 2)
      m.spacing = std::max(m.spacing, dbu(micron(name, c, 1)));
    else if (key == "SPACING" && w.size() == 5 && w[2] == "RANGE")
      m.rows.push_back({dbu(micron(name, c, 3)), dbu(micron(name, c, 1))});
    else if (key == "SPACING" && w.size() >= 6 && w[2] == "ENDOFLINE" && w[4] == "WITHIN" && w.size() == 6) {
      m.eolSpace = dbu(micron(name, c, 1));
      m.eolWidth = dbu(micron(name, c, 3));
    } else if (key == "SPACINGTABLE" && w.size() > 2 && w[1] == "PARALLELRUNLENGTH") {
      size_t i = 2;
      while (i < w.size() && w[i] != "WIDTH")
        ++i;
      size_t columns = i - 2;
      if (!columns)
        unsupported(name, c, "empty table");
      int rows = 0;
      while (i < w.size()) {
        if (w[i] != "WIDTH" || i + 1 + columns >= w.size())
          unsupported(name, c, "malformed PARALLELRUNLENGTH table");
        int width = dbu(micron(name, c, i + 1));
        int first = dbu(micron(name, c, i + 2)), last = dbu(micron(name, c, i + 1 + columns));
        if (!rows)
          prlSpacing = first;
        m.rows.push_back({width, last});
        ++rows;
        i += 2 + columns;
      }
      m.wideTable = rows > 1;
    } else if (key == "PROPERTY") {
      const string &kind = w[1];
      vector<string> v(w.begin() + 2, w.end());
      if (kind == "LEF58_TYPE" || kind == "LEF58_PITCH" || kind == "LEF58_RIGHTWAYONGRIDONLY" ||
          kind == "LEF58_RECTONLY") {
        // brx routes default-width rectangles on the DEF tracks in the
        // preferred direction; these rules also forbid wrong-way jogs.
        m.rectOnly |= kind == "LEF58_RECTONLY";
        m.rightWayOnly |= kind == "LEF58_RIGHTWAYONGRIDONLY";
        continue;
      }
      if (kind == "LEF58_WIDTHTABLE") {
        m.widthTable = true;
        bool listed = false;
        for (size_t i = 1; i < v.size(); ++i)
          if (v[i] != "WRONGDIRECTION" && dbu(micron(name, c, i + 2)) == m.width)
            listed = true;
        if (v.empty() || v[0] != "WIDTHTABLE" || has(c, "ORTHOGONAL") || !listed)
          problem(c, "the default width must be a WIDTHTABLE entry");
      } else if (kind == "LEF58_SPACING" && v.size() >= 5 && v[0] == "SPACING" && v[2] == "ENDOFLINE" &&
                 v[4] == "WITHIN") {
        // SPACING s ENDOFLINE w WITHIN d [ENDTOEND e] [PARALLELEDGE p WITHIN q]
        size_t i = 6;
        int endToEnd = 0;
        while (i < v.size()) {
          if (v[i] == "ENDTOEND" && i + 1 < v.size()) {
            endToEnd = dbu(micron(name, c, i + 3));
            i += 2;
          } else if (v[i] == "PARALLELEDGE" && i + 3 < v.size() && v[i + 2] == "WITHIN")
            i += 4;
          else
            unsupported(name, c, "end-of-line option " + v[i]);
        }
        if (m.eolWidth)
          unsupported(name, c, "a second end-of-line rule");
        m.eolSpace = dbu(micron(name, c, 3));
        m.eolWidth = dbu(micron(name, c, 5));
        m.endToEnd = endToEnd;
      } else if (kind == "LEF58_EOLKEEPOUT" && v.size() >= 6 && v[0] == "EOLKEEPOUT" && v[2] == "EXTENSION" &&
                 (v.size() == 6 || (v.size() == 7 && v[6] == "CORNERONLY"))) {
        if (m.keepoutWidth)
          unsupported(name, c, "a second keepout rule");
        m.keepoutWidth = dbu(micron(name, c, 3));
        m.keepoutBackward = dbu(micron(name, c, 5));
        m.keepoutSide = dbu(micron(name, c, 6));
        m.keepoutForward = dbu(micron(name, c, 7));
      } else if (kind == "LEF58_CORNERSPACING" && v.size() >= 5 && v[0] == "CORNERSPACING" &&
                 v[1] == "CONVEXCORNER") {
        size_t i = 2;
        if (v[i] == "CORNERONLY")
          i += 2;
        if (i + 3 >= v.size() || v[i] != "WIDTH")
          unsupported(name, c, "convex corner option " + v[i]);
        for (; i + 3 < v.size() && v[i] == "WIDTH" && v[i + 2] == "SPACING"; i += 4)
          m.corner = std::max(m.corner, dbu(micron(name, c, i + 5)));
        if (i != v.size())
          unsupported(name, c, "corner spacing option " + v[i]);
      } else
        problem(c);
    } else
      problem(c);
    } catch (const std::runtime_error &e) {
      problem(c, e.what());
    }
  m.spacing = std::max(m.spacing, prlSpacing);
  if (!m.spacing)
    fail("routing layer " + name + " has no minimum SPACING");
  return m;
}
Cut readCut(const string &name, const Layer &l, int cutWidth, int cutLength) {
  Cut cut;
  cut.name = name;
  auto problem = [&](const Clause &c, const string &why = "") {
    cut.problems.push_back(text(c) + " (" + c.where + ")" + (why.empty() ? "" : " -- " + why));
  };
  std::set<string> defaultClass, classes{"CUTCLASS"};
  for (const auto &c : l.rules)
    if (c.words[0] == "PROPERTY" && c.words[1] == "LEF58_CUTCLASS")
      try {
        const auto &v = c.words;
        if (v.size() < 6 || v[2] != "CUTCLASS" || v[4] != "WIDTH")
          unsupported(name, c);
        int width = dbu(micron(name, c, 5));
        int length = v.size() > 7 && v[6] == "LENGTH" ? dbu(micron(name, c, 7)) : width;
        classes.insert(v[3]);
        if (std::minmax(width, length) == std::minmax(cutWidth, cutLength))
          defaultClass.insert(v[3]);
      } catch (const std::runtime_error &e) {
        problem(c, e.what());
      }
  for (const auto &c : l.rules)
    try {
    const auto &w = c.words;
    const string &key = w[0];
    if (inert.count(key) || key == "WIDTH" || key == "ENCLOSURE" || key == "PREFERENCLOSURE" ||
        key == "ARRAYSPACING")
      continue; // single default cuts: the LEF's own default vias satisfy its enclosure
    if (key == "SPACING" && w.size() == 2) {
      cut.spacing = std::max(cut.spacing, dbu(micron(name, c, 1)));
      cut.plainSpacing = std::max(cut.plainSpacing, dbu(micron(name, c, 1)));
    } else if (key == "SPACING" && w.size() == 6 && w[2] == "ADJACENTCUTS" && w[4] == "WITHIN") {
      // A cut with n or more neighbours within the distance keeps the larger
      // spacing to them. Routed cuts keep it to every cut; pin cuts count
      // their neighbours (CutGrid::check).
      if (cut.adjacentCount)
        throw std::runtime_error("more than one ADJACENTCUTS rule");
      cut.spacing = std::max(cut.spacing, dbu(micron(name, c, 1)));
      cut.adjacentSpacing = dbu(micron(name, c, 1));
      cut.adjacentCount = std::stoi(w[3]);
      cut.adjacentWithin = dbu(micron(name, c, 5));
    }
    else if (key == "PROPERTY" && w[1] == "LEF58_CUTCLASS")
      continue;
    else if (key == "PROPERTY" && w[1] == "LEF58_EOLENCLOSURE" && w.size() == 5 && w[2] == "EOLENCLOSURE")
      cut.lineEndEnclosures.push_back({dbu(micron(name, c, 3)), dbu(micron(name, c, 4))});
    else if (key == "PROPERTY" && w[1] == "LEF58_SPACINGTABLE" && w.size() >= 5 && w[2] == "SPACINGTABLE" &&
             w[3] == "DEFAULT") {
      // Only the default spacing may apply: every class pair entry is "-".
      for (size_t i = 5; i < w.size(); ++i)
        if (w[i] != "-" && !classes.count(w[i]))
          unsupported(name, c, "class-pair cut spacing " + w[i]);
      cut.spacing = std::max(cut.spacing, dbu(micron(name, c, 4)));
    } else if (key == "PROPERTY" && w[1] == "LEF58_ENCLOSURE" && w.size() >= 5 && w[2] == "ENCLOSURE" &&
               w[3] == "CUTCLASS") {
      if (!defaultClass.count(w[4]))
        continue;
      bool eol = has(c, "EOL"), sided = has(c, "ABOVE") || has(c, "BELOW");
      cut.eolEnclosures += eol;
      cut.plainEnclosures += !eol;
      cut.sidedEnclosures += sided;
    } else
      problem(c);
    } catch (const std::runtime_error &e) {
      problem(c, e.what());
    }
  if (!cut.spacing)
    fail("cut layer " + name + " has no SPACING");
  return cut;
}
// A via landing wider than the wire must keep the side spacing to a default
// wire on the next track; spacing rows apply to the landing's smaller side.
// With MINENCLOSEDAREA, landings on adjacent tracks must not touch, so the
// routed metal of a layer encloses no area. Returns the violated condition.
// The centre distance below which a via landing leaves a wire on a
// neighbouring track short of the spacing; 0 when it fits between tracks.
int landingReach(const Metal &m, const Shape &s) {
  int cross = m.horizontal ? s.y2 : s.x2, along = m.horizontal ? s.x2 : s.y2;
  int spacing = m.spacing;
  for (auto [rowWidth, rowSpacing] : m.rows)
    if (2 * std::min(cross, along) > rowWidth)
      spacing = std::max(spacing, rowSpacing);
  int reach = cross + m.width / 2 + spacing;
  return 2 * cross > m.width && reach > m.pitch ? reach : 0;
}
// A landing that reaches the next track blocks it (rule::lowerReach).
string landingProblem(const Metal &m, const Shape &s, int otherCross) {
  int cross = m.horizontal ? s.y2 : s.x2;
  if (m.enclosedArea && cross + std::max(otherCross, m.width / 2) >= m.pitch)
    return "MINENCLOSEDAREA on " + m.name + ": via landings on adjacent tracks may touch";
  return "";
}
// Library SAMENET spacing may relax, never tighten, the layer rules.
void checkLibrarySpacing(const Library &lib) {
  for (const auto &c : lib.spacing) {
    const auto &w = c.words;
    if (w.size() >= 4 && w[0] == "SAMENET") {
      bool stack = w.size() == 5 && w[4] == "STACK";
      double v = std::strtod(w[3].c_str(), nullptr);
      if ((w.size() == 4 && w[1] == w[2]) || stack || v == 0)
        continue;
    }
    fail("unsupported library SPACING rule (" + c.where + "): " + text(c));
  }
}
// The plain ENCLOSURE [BELOW | ABOVE] a b rules of a cut layer, below [0]
// and above [1]. A rule with a further condition (WIDTH, LENGTH,
// EXCEPTEXTRACUT) applies to other metal than brx's own vias and is left
// out, as are the LEF58_ENCLOSURE properties.
std::array<vector<std::array<int, 2>>, 2> cutEnclosures(const string &name, const Layer &l) {
  std::array<vector<std::array<int, 2>>, 2> out;
  for (const auto &c : l.rules) {
    const auto &w = c.words;
    if (w.empty() || w[0] != "ENCLOSURE")
      continue;
    size_t i = 1;
    bool below = true, above = true;
    if (w.size() > 1 && (w[1] == "BELOW" || w[1] == "ABOVE")) {
      below = w[1] == "BELOW";
      above = !below;
      i = 2;
    }
    if (w.size() != i + 2)
      continue;
    std::array<int, 2> rule{dbu(micron(name, c, i)), dbu(micron(name, c, i + 1))};
    if (below)
      out[0].push_back(rule);
    if (above)
      out[1].push_back(rule);
  }
  return out;
}
struct DefaultVia {
  string name;
  Shape lower, cut, upper;
  bool generated = false;
};
// Signal pins of the library with a rectangle on the pin layer that can
// enclose the given pad.
int enclosingPins(const Library &lib, const string &layer, const Shape &pad) {
  int count = 0;
  for (const auto &[name, m] : lib.masters)
    for (const auto &pin : m.pins)
      if (pin.use != "POWER" && pin.use != "GROUND" &&
          std::any_of(pin.shapes.begin(), pin.shapes.end(), [&](const Shape &s) {
            return s.layer == layer && s.x2 - s.x1 >= pad.x2 - pad.x1 && s.y2 - s.y1 >= pad.y2 - pad.y1;
          }))
        ++count;
  return count;
}
// Single-cut vias a VIARULE GENERATE rule yields for lo/cut/hi: the cut
// rectangle with each metal enclosure in either orientation.
vector<DefaultVia> generatedVias(const Library &lib, const Metal &lo, const string &cut, const Metal &hi) {
  vector<DefaultVia> out;
  for (const auto &rule : lib.generateRules) {
    if (rule.cut.layer != cut || rule.enclosures[0].first != lo.name || rule.enclosures[1].first != hi.name)
      continue;
    const Shape &c = rule.cut;
    if (c.x1 != -c.x2 || c.y1 != -c.y2)
      continue;
    auto [a0, b0] = std::pair(rule.enclosures[0].second[0], rule.enclosures[0].second[1]);
    auto [a1, b1] = std::pair(rule.enclosures[1].second[0], rule.enclosures[1].second[1]);
    for (int o0 = 0; o0 < 2; ++o0)
      for (int o1 = 0; o1 < 2; ++o1) {
        int x0 = o0 ? b0 : a0, y0 = o0 ? a0 : b0, x1 = o1 ? b1 : a1, y1 = o1 ? a1 : b1;
        DefaultVia v{"BRX_" + rule.name + "_" + std::to_string(2 * o0 + o1),
                     {lo.name, c.x1 - x0, c.y1 - y0, c.x2 + x0, c.y2 + y0},
                     c,
                     {hi.name, c.x1 - x1, c.y1 - y1, c.x2 + x1, c.y2 + y1},
                     true};
        out.push_back(v);
      }
  }
  return out;
}
// The default via of a cut has one centred rectangle per layer, and each
// routing landing is at least as wide as the default wire of its layer;
// the narrowest landings win. The lowest cut lands on cell pins: its
// pin-layer pad may have any shape, and the pad that fits inside the most
// library pins is used. LEF DEFAULT vias come first; a cut without one uses
// a via generated from the LEF VIARULE GENERATE rules. Failing both, with
// `narrowTop`, an upper landing narrower than the wire is taken when the
// end of a wire covers it (the upper layer is then the top routing layer).
std::optional<DefaultVia> defaultVia(const Library &lib, const Metal &lo, const string &cut, const Metal &hi,
                                     bool pinCut, const Shape *otherPad = nullptr, bool narrowTop = false) {
  vector<DefaultVia> candidates;
  for (const auto &[name, shapes] : lib.vias) {
    if (shapes.size() != 3 || !lib.defaultVias.count(name))
      continue;
    DefaultVia v{name, {}, {}, {}};
    int found = 0;
    for (const auto &s : shapes) {
      if (s.x1 != -s.x2 || s.y1 != -s.y2)
        found = -9;
      if (s.layer == lo.name)
        v.lower = s, found += 1;
      else if (s.layer == cut)
        v.cut = s, found += 2;
      else if (s.layer == hi.name)
        v.upper = s, found += 4;
    }
    if (found == 7)
      candidates.push_back(v);
  }
  // An alternative pin cut via has a differently shaped pin-layer pad.
  auto samePad = [&](const DefaultVia &v) {
    return otherPad && v.lower.x2 == otherPad->x2 && v.lower.y2 == otherPad->y2;
  };
  candidates.erase(std::remove_if(candidates.begin(), candidates.end(), samePad), candidates.end());
  std::optional<DefaultVia> best;
  const auto lefCandidates = candidates;
  for (int pass = 0; pass < (narrowTop ? 4 : 2) && !best; ++pass) {
    if (pass % 2) {
      // A VIARULE GENERATE via must also meet the cut layer's ENCLOSURE rules.
      auto rules = cutEnclosures(cut, lib.layers.at(cut));
      auto meets = [&](const vector<std::array<int, 2>> &list, const Shape &c, const Shape &m) {
        int ox = std::min(c.x1 - m.x1, m.x2 - c.x2), oy = std::min(c.y1 - m.y1, m.y2 - c.y2);
        return list.empty() || std::any_of(list.begin(), list.end(), [&](std::array<int, 2> r) {
                 return (ox >= r[0] && oy >= r[1]) || (ox >= r[1] && oy >= r[0]);
               });
      };
      candidates = generatedVias(lib, lo, cut, hi);
      candidates.erase(std::remove_if(candidates.begin(), candidates.end(),
                                      [&](const DefaultVia &v) {
                                        return samePad(v) || !meets(rules[0], v.cut, v.lower) ||
                                               !meets(rules[1], v.cut, v.upper);
                                      }),
                       candidates.end());
    } else
      candidates = lefCandidates;
    long long bestLength = 0, bestArea = 0;
    int bestPins = 0, bestExcess = 0;
    for (const auto &v : candidates) {
      auto cross = [](const Shape &s, bool horizontal) { return horizontal ? s.y2 : s.x2; };
      auto along = [](const Shape &s, bool horizontal) { return horizontal ? s.x2 : s.y2; };
      int lowerExcess = pinCut ? 0 : 2 * cross(v.lower, lo.horizontal) - lo.width;
      int upperExcess = 2 * cross(v.upper, hi.horizontal) - hi.width;
      if (pass >= 2 && upperExcess < 0 && 2 * along(v.upper, hi.horizontal) <= hi.width)
        upperExcess = 0;
      if (lowerExcess < 0 || upperExcess < 0)
        continue;
      int excess = lowerExcess + upperExcess;
      long long length = along(v.lower, lo.horizontal) + along(v.upper, hi.horizontal);
      int pins = pinCut ? enclosingPins(lib, lo.name, v.lower) : 0;
      long long area = pinCut ? 1LL * v.lower.x2 * v.lower.y2 : 0;
      if (!best || excess < bestExcess ||
          (excess == bestExcess &&
           (pins > bestPins || (pins == bestPins && (area < bestArea || (area == bestArea && length < bestLength)))))) {
        best = v;
        bestLength = length;
        bestPins = pins;
        bestArea = area;
        bestExcess = excess;
      }
    }
  }
  return best;
}
} // namespace

// The DEF's UNITS DISTANCE MICRONS, read with the DEF tokenizer (comments
// and quoted strings skipped) from a prefix of the file that grows until the
// statement is complete or the COMPONENTS or NETS section begins.
int defUnits(const string &path) {
  std::ifstream in(path, std::ios::binary);
  if (!in)
    throw std::runtime_error("cannot open " + path);
  string text;
  for (size_t want = size_t(1) << 20;; want *= 4) {
    size_t have = text.size();
    text.resize(want);
    in.read(text.data() + have, std::streamsize(want - have));
    text.resize(have + size_t(in.gcount()));
    const bool whole = !in;
    int units = 0; // > 0 found, -1 a section began first
    try {
      Reader r(text, path);
      for (bool start = true; !r.eof() && !units;) {
        string word = r.take();
        if (start && word == "UNITS") {
          r.expect("DISTANCE");
          r.expect("MICRONS");
          int value = r.integer();
          r.expect(";");
          units = value > 0 ? value : -1;
        } else if (start && (word == "COMPONENTS" || word == "NETS"))
          units = -1;
        start = word == ";";
      }
    } catch (const std::runtime_error &) {
      if (whole)
        throw;
      continue; // the prefix ends inside the statement or a quoted string
    }
    if (units > 0)
      return units;
    if (units < 0 || whole)
      throw std::runtime_error(path + ": no UNITS DISTANCE MICRONS before the COMPONENTS");
  }
}

void buildTechnology(const Library &lib, const string &layerRange) {
  checkLibrarySpacing(lib);
  GRID = std::max(1, lib.manufacturingGrid);
  // The routing and cut layers in LEF order.
  vector<string> metals;
  vector<vector<string>> cutsAbove;
  for (const auto &name : lib.layerOrder) {
    const auto &type = lib.layers.at(name).type;
    if (type == "ROUTING") {
      metals.push_back(name);
      cutsAbove.emplace_back();
    } else if (type == "CUT" && !metals.empty())
      cutsAbove.back().push_back(name);
  }
  if (metals.size() < 3)
    fail("the technology LEF needs at least three routing layers");
  auto position = [&](const string &name) {
    auto it = std::find(metals.begin(), metals.end(), name);
    if (it == metals.end())
      fail("--layers: " + name + " is not a routing layer of the technology LEF");
    return int(it - metals.begin());
  };
  int bottom = 1, top = -1;
  if (!layerRange.empty()) {
    auto colon = layerRange.find(':');
    if (colon == string::npos)
      fail("--layers expects BOTTOM:TOP, got " + layerRange);
    bottom = position(layerRange.substr(0, colon));
    top = position(layerRange.substr(colon + 1));
    if (bottom < 1 || top < bottom + 1)
      fail("--layers needs a routing layer below BOTTOM for the cell pins and at least two routing layers");
  }
  const int pin = bottom - 1;
  Metal pinMetal = readMetal(metals[pin], lib.layers.at(metals[pin]));
  for (auto &p : pinMetal.problems)
    fail("unsupported LEF rule on pin layer " + metals[pin] + ": " + p);
  vector<Metal> stack;
  vector<Cut> cuts;
  vector<DefaultVia> vias;
  string stopped;
  for (int m = bottom; m < int(metals.size()) && (top < 0 || m <= top); ++m) {
    const Metal &below = stack.empty() ? pinMetal : stack.back();
    string reason;
    Metal metal = readMetal(metals[m], lib.layers.at(metals[m]));
    if (!metal.problems.empty())
      reason = "unsupported LEF rule on " + metal.name + ": " + metal.problems.front();
    if (cutsAbove[m - 1].size() != 1)
      fail("expected one cut layer between " + below.name + " and " + metal.name);
    const string cutName = cutsAbove[m - 1][0];
    std::optional<DefaultVia> via = defaultVia(lib, below, cutName, metal, stack.empty());
    bool narrowTop = false;
    if (!via && (top < 0 || m == top)) {
      via = defaultVia(lib, below, cutName, metal, stack.empty(), nullptr, true);
      narrowTop = bool(via);
    }
    std::optional<Cut> cut;
    if (!via)
      reason = reason.empty() ? "no DEFAULT via or VIARULE GENERATE for " + below.name + "/" + cutName + "/" +
                                    metal.name + " with single centred rectangles at least as wide as the wires"
                              : reason;
    else {
      int w = 2 * via->cut.x2, h = 2 * via->cut.y2;
      cut = readCut(cutName, lib.layers.at(cutName), std::min(w, h), std::max(w, h));
      if (!cut->problems.empty() && reason.empty())
        reason = "unsupported LEF rule on " + cutName + ": " + cut->problems.front();
    }
    if (via && cut && reason.empty())
      // brx ends wires at a via in the middle of the landing.
      for (auto [eolWidth, overhang] : cut->lineEndEnclosures)
        for (auto [m, s] : {std::pair<const Metal *, const Shape *>(&below, &via->lower), std::pair<const Metal *, const Shape *>(&metal, &via->upper)})
          if (m->width < eolWidth && (m->horizontal ? s->x2 - via->cut.x2 : s->y2 - via->cut.y2) < overhang &&
              !(m == &below && stack.empty()))
            reason = "LEF58_EOLENCLOSURE on " + cutName + ": the " + s->layer + " landing of " + via->name +
                     " encloses the cut less than " + std::to_string(overhang) + " DBU along the wire";
    if (via && reason.empty()) {
      auto cross = [](const Shape &s, bool horizontal) { return horizontal ? s.y2 : s.x2; };
      int previous = vias.empty() ? 0 : cross(vias.back().upper, below.horizontal);
      reason = landingProblem(metal, via->upper, cross(via->upper, metal.horizontal));
      if (reason.empty() && !stack.empty())
        reason = landingProblem(below, via->lower, std::max(previous, cross(via->lower, below.horizontal)));
      if (reason.empty() && !stack.empty())
        reason = landingProblem(below, vias.back().upper, std::max(previous, cross(via->lower, below.horizontal)));
    }
    if (below.horizontal == metal.horizontal && reason.empty())
      reason = "routing layers " + below.name + " and " + metal.name + " share a preferred direction";
    if (int(stack.size()) == NLMAX && reason.empty())
      reason = "more than " + std::to_string(NLMAX) + " routing layers";
    if (!reason.empty()) {
      if (top >= 0)
        fail(reason);
      stopped = reason;
      break;
    }
    stack.push_back(metal);
    cuts.push_back(*cut);
    vias.push_back(*via);
    if (narrowTop) {
      stopped = "the " + via->name + " landing on " + metal.name + " is narrower than its wires";
      break;
    }
  }
  if (stack.size() < 2)
    fail("fewer than two routable layers above " + pinMetal.name + (stopped.empty() ? "" : ": " + stopped));
  // Construction expects the lowest routing layer horizontal. A stack whose
  // lowest routing layer is vertical is routed transposed (x and y swapped
  // on input and back on output); LEF directions and via shapes below stay
  // in DEF axes and convert through `flip`.
  TRANSPOSED = !stack[0].horizontal;
  const bool flip = TRANSPOSED;
  if (!stopped.empty())
    std::cerr << "[tech] " << stack.back().name << " is the top routing layer; above it: " << stopped << "\n";

  NL = int(stack.size());
  MAXL = NL - 1;
  physicalLayers.clear();
  cutLayers.clear();
  // The pin layer is vertical in routing axes: the pin cut's pad spans
  // padHalf across it and lowerPad[0] along it.
  PIN = {pinMetal.name, flip ? vias[0].lower.y2 : vias[0].lower.x2, pinMetal.spacing, pinMetal.width, pinMetal.rows};
  // A second pin cut via with a differently shaped pin pad, for pins the
  // default one cannot enter.
  ALT = {};
  if (auto alt = defaultVia(lib, pinMetal, cuts[0].name, stack[0], true, &vias[0].lower)) {
    auto along = [](const Shape &s, bool horizontal) { return horizontal ? s.x2 : s.y2; };
    auto cross = [](const Shape &s, bool horizontal) { return horizontal ? s.y2 : s.x2; };
    ALT.name = alt->name;
    ALT.padAlong = along(alt->lower, pinMetal.horizontal);
    ALT.padHalf = cross(alt->lower, pinMetal.horizontal);
    ALT.upperPad = along(alt->upper, stack[0].horizontal);
    ALT.upperCross = cross(alt->upper, stack[0].horizontal);
    // Ordinary pin access takes it where its pad fits the pin better only
    // when nothing above the pin layer differs from the default via.
    ALT.ordinary = alt->cut.x2 == vias[0].cut.x2 && alt->cut.y2 == vias[0].cut.y2 &&
                   alt->upper.x2 == vias[0].upper.x2 && alt->upper.y2 == vias[0].upper.y2;
    if (alt->generated)
      for (const Shape *s : {&alt->lower, &alt->cut, &alt->upper})
        ALT.generated += " + RECT " + s->layer + " ( " + std::to_string(s->x1) + " " + std::to_string(s->y1) + " ) ( " +
                         std::to_string(s->x2) + " " + std::to_string(s->y2) + " )";
  }
  physicalLayers[pinMetal.name] = 0;
  std::fill(std::begin(rule::minimumCutWidth), std::end(rule::minimumCutWidth), 0);
  rule::minimumCutWidth[0] = pinMetal.minimumCutWidth;
  auto along = [](const Shape &s, bool horizontal) { return horizontal ? s.x2 : s.y2; };
  auto cross = [](const Shape &s, bool horizontal) { return horizontal ? s.y2 : s.x2; };
  rule::anyLandingReaches = false;
  for (int k = 0; k < NL; ++k) {
    const auto &v = vias[k];
    const Metal &lo = k ? stack[k - 1] : pinMetal, &hi = stack[k];
    rule::lowerPad[k] = along(v.lower, lo.horizontal);
    rule::upperPad[k] = along(v.upper, hi.horizontal);
    rule::lowerCross[k] = cross(v.lower, lo.horizontal);
    rule::upperCross[k] = cross(v.upper, hi.horizontal);
    rule::lowerReach[k] = k ? landingReach(lo, v.lower) : 0;
    rule::upperReach[k] = landingReach(hi, v.upper);
    rule::landingReaches[k] = rule::lowerReach[k] || rule::upperReach[k];
    rule::anyLandingReaches |= rule::landingReaches[k];
    auto blocked = [](int reach, const Metal &m) { return reach ? 2 * ((reach - 1) / m.pitch) : 0; };
    rule::viaWeight[k] = 1 + blocked(rule::lowerReach[k], lo) + blocked(rule::upperReach[k], hi);
    generatedVia[k].clear();
    if (v.generated)
      for (const Shape *s : {&v.lower, &v.cut, &v.upper})
        generatedVia[k] += " + RECT " + s->layer + " ( " + std::to_string(s->x1) + " " + std::to_string(s->y1) +
                           " ) ( " + std::to_string(s->x2) + " " + std::to_string(s->y2) + " )";
    // Cut half sizes in routing axes; construction x is routing y.
    cutHalfX[k] = flip ? v.cut.y2 : v.cut.x2;
    cutHalfY[k] = flip ? v.cut.x2 : v.cut.y2;
    rule::cutWidth[k] = 2 * cutHalfY[k];
    rule::cutHeight[k] = 2 * cutHalfX[k];
    rule::cutSpacing[k] = rule::cutDiagonalSpacing[k] = cuts[k].spacing;
    rule::adjacentCount[k] = cuts[k].adjacentCount;
    rule::adjacentWithin[k] = cuts[k].adjacentWithin;
    rule::adjacentSpacing[k] = cuts[k].adjacentSpacing;
    rule::plainCutSpacing[k] = cuts[k].plainSpacing;
    cutLayerName[k] = cuts[k].name;
    cutLayers[cuts[k].name] = k;
    auto enclosures = cutEnclosures(cuts[k].name, lib.layers.at(cuts[k].name));
    rule::enclosure[k][0] = enclosures[0];
    rule::enclosure[k][1] = enclosures[1];
    CI[k] = {2 * std::max(v.cut.x2, v.cut.y2) * KS, cuts[k].spacing * KS, v.name, lo.name};
  }
  // ASAP7 deck V1.S.1: two pin-access cuts on parallel tracks that are not
  // aligned keep 27 nm. A wider LEF cut spacing supersedes it.
  rule::cutDiagonalSpacing[0] = std::max(rule::cutSpacing[0], deckNm(27));
  rule::viaCost = (20 * stack[0].pitch + 4) / 9;
  for (int l = 0; l < NL; ++l) {
    const Metal &m = stack[l];
    physicalLayers[m.name] = l + 1;
    rule::minimumCutWidth[l + 1] = m.minimumCutWidth;
    rule::pitch[l] = m.pitch;
    rule::halfWidth[l] = m.width / 2;
    {
      const int db = lib.databaseMicrons ? lib.databaseMicrons : dbuPerMicron;
      rule::dbScale = double(db) / dbuPerMicron;
      rule::dbWidth[l] = std::llround(m.widthMicrons * db);
      rule::exactWidth[l] = db % dbuPerMicron == 0 && rule::dbWidth[l] == 2LL * rule::halfWidth[l] * (db / dbuPerMicron);
      if (!rule::exactWidth[l])
        std::cerr << "[tech] " << m.name << ": WIDTH " << m.widthMicrons << " um is " << rule::dbWidth[l]
                  << " OpenDB units, not 2 x " << rule::halfWidth[l] << " DEF units: jogs there stay RECT patches\n";
    }
    rule::parallelSpacing[l] = m.spacing;
    long long areaLength = m.area ? (m.area + m.width - 1) / m.width : 0;
    rule::minLength[l] = int(std::max<long long>(areaLength, m.minSize));
    rule::minSize[l] = m.minSize;
    bool eolEnds = m.eolWidth > m.width, keepoutEnds = m.keepoutWidth > m.width;
    rule::endToEnd[l] = eolEnds ? (m.endToEnd ? m.endToEnd : m.eolSpace) : m.spacing;
    rule::gap[l] = std::max({m.spacing, eolEnds ? rule::endToEnd[l] : 0, keepoutEnds ? m.keepoutForward : 0});
    rule::corner[l] = m.corner;
    rule::enclosesNoArea[l] = m.enclosedArea;
    rule::eolWidth[l] = m.eolWidth;
    rule::eolSpace[l] = m.eolSpace;
    rule::keepoutWidth[l] = m.keepoutWidth;
    rule::keepoutSide[l] = m.keepoutSide;
    rule::keepoutForward[l] = m.keepoutForward;
    rule::prlRows[l] = 0;
    for (auto [width, spacing] : m.rows) {
      if (rule::prlRows[l] == rule::PRLMAX)
        fail("too many wide-spacing rows on " + m.name);
      rule::prlWidth[l][rule::prlRows[l]] = width;
      rule::prlSpacing[l][rule::prlRows[l]++] = spacing;
    }
    rule::wideTable[l] = m.wideTable;
    rule::wideAboveDefault[l] = m.wideTable && m.rows.size() > 1 && m.rows[1].first - m.width <= GRID;
    // ASAP7 deck M4.S.5/M5.S.5: wires on adjacent tracks closer than 25 nm
    // run in parallel for at least 44 nm. The LEF expresses the same tip zone
    // as an end-of-line keepout that extends backward along the wire.
    rule::minimumRun[l] =
        m.keepoutWidth && m.keepoutBackward > 0 && m.pitch - m.width < deckNm(25) ? deckNm(44) * KS : 0;
  }
  for (int l = 0; l < NL; ++l) {
    const Metal &m = stack[l];
    int ext = rule::halfWidth[l] * KS;
    // A landing that reaches the next tracks claims its own length with the
    // cut (wideLandings) and leaves the wire pad alone.
    int pad = std::max(rule::upperReach[l] ? 0 : rule::upperPad[l],
                       l + 1 < NL && !rule::lowerReach[l + 1] ? rule::lowerPad[l + 1] : 0) *
              KS;
    LI[l] = {m.name, m.horizontal != flip, 2 * ext, rule::gap[l] * KS, pad, ext, 0, 0, 0};
    rule::tracksAlongX[l] = LI[l].vert;
    rule::layers = NL;
  }
  // Wrong-way jogs: a wire of the layer's width across the tracks it joins.
  // A layer takes them when no rule restricts shapes to preferred-direction
  // rectangles or listed widths, and none of the line-end rules (end-of-line
  // spacing, keepout, convex corner, minimum parallel run) applies: the jog's
  // edges then only need the spacing of a shape its width, which its crossed
  // tracks keep (jogGap, kept for the via-pad length the router reserves
  // there). The runs it joins end one via pad beyond it, so
  // the pad must be at least the wire's width. The jog is no wider than the
  // wire: a jog one via pad long would be wider metal, which needs a wider
  // spacing over a long run (the PRL table, a foundry deck's wide-metal
  // rule) from the next jog on its track.
  for (int l = 0; l < NL; ++l) {
    const Metal &m = stack[l];
    vector<string> no;
    if (m.rectOnly)
      no.push_back("LEF58_RECTONLY");
    if (m.rightWayOnly)
      no.push_back("LEF58_RIGHTWAYONGRIDONLY");
    if (m.widthTable)
      no.push_back("LEF58_WIDTHTABLE");
    if (m.eolWidth)
      no.push_back("end-of-line spacing");
    if (m.keepoutWidth)
      no.push_back("LEF58_EOLKEEPOUT");
    if (m.corner)
      no.push_back("LEF58_CORNERSPACING");
    if (rule::minimumRun[l])
      no.push_back("minimum parallel run");
    rule::jogWidth[l] = 2 * rule::halfWidth[l];
    if (2 * (LI[l].pad / KS) < m.width)
      no.push_back("via pad shorter than the wire width");
    // A jog is written jogWidth = 2 halfWidth DEF units wide: only when that
    // is the wire's width exactly, or it would be narrower than WIDTH.
    if (!rule::exactWidth[l])
      no.push_back("wire width not 2 x halfWidth DEF units");
    // The router reserves the via-pad length on every crossed track
    // (jogPads) and keeps the spacing of metal that long between jogs, which
    // the narrower wire clears.
    rule::jogGap[l] = rule::fixedSideSpacing(l, 2 * (LI[l].pad / KS));
    // Jogs step layer-0 trunks around pin pads; the upper layers keep
    // preferred-direction wires.
    rule::wrongWayJogs[l] = l == 0 && no.empty();
    if (l == 0) {
      string why;
      for (auto &s : no)
        why += (why.empty() ? "" : ", ") + s;
      std::cerr << "[tech] wrong-way jogs on " << m.name << ": "
                << (no.empty() ? "yes, " + std::to_string(rule::jogWidth[l]) + " DBU wide, spacing " +
                                     std::to_string(rule::jogGap[l])
                               : "no (" + why + ")")
                << "\n";
    }
  }
  // A cut layer whose LEF58_ENCLOSURE has only end-of-line clauses for both
  // metals permits its default cut flush with the end of the upper landing;
  // the ASAP7 KLayout deck (V5.M6.AUX.2) requires exactly that.
  FLUSH = -1;
  for (int k = 1; k < NL; ++k)
    if (cuts[k].eolEnclosures && !cuts[k].plainEnclosures && !cuts[k].sidedEnclosures) {
      if (FLUSH >= 0)
        fail("more than one cut layer with end-of-line-only enclosure (" + cuts[FLUSH].name + ", " +
             cuts[k].name + ")");
      FLUSH = k;
    }
  if (FLUSH >= 0 && (FLUSH + 1 >= NL || FLUSH < 2 || !LI[FLUSH].vert))
    fail("flush " + cuts[FLUSH].name + " landings need a horizontal " + stack[FLUSH].name +
         " with two routing layers below and one above");
  defaultRoutingTop = FLUSH >= 0 ? FLUSH - 1 : MAXL;
  // The flush via brx writes (def_pin_via.cpp): the default lower plate and
  // an upper plate flush with one side of the cut.
  if (FLUSH >= 0) {
    int k = FLUSH, cx = cutHalfX[k], cy = cutHalfY[k], reach = 2 * rule::upperPad[k] - cx;
    int lower = rule::halfWidth[k - 1], pad = rule::lowerPad[k], upper = rule::halfWidth[k];
    if (!rule::encloses(k, false, cx, cy, -lower, -pad, lower, pad) ||
        !rule::encloses(k, true, cx, cy, -cx, -upper, reach, upper))
      fail("the flush " + cuts[k].name + " via does not meet the ENCLOSURE rules of " + cuts[k].name);
  }
  rule::anyWideLanding = false;
  for (int l = 0; l < NL; ++l) {
    int span = std::max(rule::upperCross[l], l + 1 < NL ? rule::lowerCross[l + 1] : 0);
    if (l == 0 && !ALT.name.empty())
      span = std::max(span, ALT.upperCross);
    rule::wideLanding[l] = span > rule::halfWidth[l];
    rule::anyWideLanding |= rule::wideLanding[l];
  }
  viaReach = 0;
  for (int k = 0; k < NL; ++k)
    viaReach = std::max({viaReach, rule::lowerPad[k], rule::upperPad[k]});
  if (FLUSH >= 0)
    viaReach = std::max(viaReach, flushFar());
  std::cerr << "[tech] routing " << stack.front().name << "-" << stack.back().name << " (" << NL << " layers), pins on "
            << PIN.name << ", " << dbuPerMicron << " DBU/um" << (TRANSPOSED ? ", transposed" : "")
            << (FLUSH >= 0 ? ", flush " + cuts[FLUSH].name : string()) << "\n";
}

namespace {
// Reflection across the diagonal, x <-> y. It maps DEF orientation o to the
// orientation that places the reflected master onto the reflected instance.
string transposedOrientation(const string &o) {
  static const std::map<string, string> swap{{"N", "N"},   {"S", "S"},   {"FN", "FS"}, {"FS", "FN"},
                                             {"W", "E"},   {"E", "W"},   {"FW", "FW"}, {"FE", "FE"}};
  auto it = swap.find(o);
  if (it == swap.end())
    fail("unsupported DEF orientation " + o);
  return it->second;
}
void transpose(Shape &s) {
  std::swap(s.x1, s.y1);
  std::swap(s.x2, s.y2);
}
} // namespace
void transposeInput(Library &lib, Design &d) {
  if (!TRANSPOSED)
    return;
  for (auto &[name, m] : lib.masters) {
    std::swap(m.width, m.height);
    for (auto &p : m.pins)
      for (auto &s : p.shapes)
        transpose(s);
    for (auto &s : m.obs)
      transpose(s);
  }
  for (auto &[name, shapes] : lib.vias)
    for (auto &s : shapes)
      transpose(s);
  for (auto &[name, layer] : lib.layers)
    if (layer.direction == "HORIZONTAL" || layer.direction == "VERTICAL")
      layer.direction = layer.direction == "HORIZONTAL" ? "VERTICAL" : "HORIZONTAL";
  std::swap(d.width, d.height);
  std::swap(d.gcellPitch[0], d.gcellPitch[1]);
  std::swap(d.gcellOrigin[0], d.gcellOrigin[1]);
  for (auto &t : d.tracks)
    t.axis = t.axis == "X" ? "Y" : "X";
  for (auto &c : d.cells) {
    std::swap(c.at.x, c.at.y);
    c.orient = transposedOrientation(c.orient);
  }
  for (auto &p : d.ports)
    for (auto &s : p.shapes)
      transpose(s);
  for (auto &s : d.fixed)
    transpose(s);
  for (auto &run : d.fixedCuts) {
    transpose(run.first);
    std::swap(run.step.x, run.step.y);
  }
  for (auto &[name, shapes] : d.vias)
    for (auto &s : shapes)
      transpose(s);
}
} // namespace brx::io
