// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include <filesystem>
#include <fstream>
#include "brx/pipeline.hpp"
#include "brx/io/board_input.hpp"
#include "brx/physical.hpp"
namespace {
constexpr const char *usage =
    "brx (--lef FILE.lef ... | --lef-dir DIR) --def PLACED.def --out ROUTED.def [--threads N] [--seed S]\n"
    "  --lef FILE      a LEF file; repeat for each (technology LEF first)\n"
    "  --lef-dir DIR   the technology LEF and the cell LEFs in DIR that the DEF uses\n"
    "  --def FILE      placed input DEF\n"
    "  --out FILE      routed output DEF\n"
    "  --threads N     worker threads, 1-128 (default 16); the output does not depend on N\n"
    "  --seed S        refinement seed (default 701)";
unsigned number(const string &input) {
  unsigned value;
  auto [end, error] = from_chars(input.data(), input.data() + input.size(), value);
  if (error != errc{} || end != input.data() + input.size())
    throw invalid_argument("expected an unsigned integer, got " + input);
  return value;
}
// Macro names placed in a DEF's COMPONENTS section.
set<string> placedMacros(const string &def) {
  ifstream in(def);
  if (!in)
    throw runtime_error("cannot open " + def);
  set<string> macros;
  string line;
  bool inside = false;
  while (getline(in, line)) {
    istringstream words(line);
    string first;
    if (!(words >> first))
      continue;
    if (!inside) {
      inside = first == "COMPONENTS";
      continue;
    }
    if (first == "END")
      break;
    string instance, macro;
    if (first == "-" && words >> instance >> macro)
      macros.insert(macro);
  }
  return macros;
}
// The *.lef files of a directory that a design needs: every technology LEF
// (one that defines routing layers), then each LEF that defines a macro the
// DEF places. Each group is read in name order.
vector<string> lefDirectory(const string &dir, const set<string> &used) {
  vector<string> tech, cells;
  for (auto &entry : filesystem::directory_iterator(dir)) {
    auto path = entry.path();
    if (!entry.is_regular_file() || path.extension() != ".lef")
      continue;
    ifstream in(path);
    if (!in)
      throw runtime_error("cannot open " + path.string());
    string line, word, name;
    bool routing = false, needed = false;
    while (getline(in, line)) {
      routing = routing || line.find("TYPE ROUTING") != string::npos;
      istringstream words(line);
      if (words >> word && word == "MACRO" && words >> name)
        needed = needed || used.count(name);
    }
    if (routing)
      tech.push_back(path.string());
    else if (needed)
      cells.push_back(path.string());
  }
  sort(tech.begin(), tech.end());
  sort(cells.begin(), cells.end());
  if (tech.empty())
    throw invalid_argument("--lef-dir " + dir + ": no technology LEF (no routing layers) found");
  tech.insert(tech.end(), cells.begin(), cells.end());
  return tech;
}
} // namespace
// Defined only when GCC profiling (--coverage, -fprofile-arcs or
// -fprofile-generate) links its runtime, which writes counters at exit.
extern "C" void __gcov_init(void *) __attribute__((weak));
int main(int argc, char **argv) try {
  if (argc == 2 && string(argv[1]) == "--help") {
    cout << usage << '\n';
    return 0;
  }
  vector<string> lefs, lefDirs;
  string def, out;
  unsigned threads = 16, seed = 701;
  set<string> seen;
  for (int i = 1; i < argc; ++i) {
    string flag = argv[i];
    if (i + 1 == argc)
      throw invalid_argument("missing value for " + flag);
    string value = argv[++i];
    if (flag != "--lef" && flag != "--lef-dir" && !seen.insert(flag).second)
      throw invalid_argument("duplicate " + flag);
    if (flag == "--lef")
      lefs.push_back(value);
    else if (flag == "--lef-dir")
      lefDirs.push_back(value);
    else if (flag == "--def")
      def = value;
    else if (flag == "--out")
      out = value;
    else if (flag == "--threads")
      threads = number(value);
    else if (flag == "--seed")
      seed = number(value);
    else
      throw invalid_argument("unknown option " + flag);
  }
  if (!lefDirs.empty() && !def.empty()) {
    auto used = placedMacros(def);
    vector<string> found;
    for (auto &dir : lefDirs)
      for (auto &lef : lefDirectory(dir, used))
        found.push_back(lef);
    lefs.insert(lefs.begin(), found.begin(), found.end());
    cerr << "[lef-dir] reading " << found.size() << " LEF files\n";
  }
  if (lefs.empty() || def.empty() || out.empty())
    throw invalid_argument(usage);
  if (!threads || threads > 128)
    throw invalid_argument("--threads must be in [1,128]");
  omp_set_dynamic(0);
  omp_set_num_threads(threads);
  double start = now();
  auto doc = brx::io::load(lefs, def);
  cerr << "[input] " << fixed << setprecision(3) << now() - start << " s, " << NETS.size() << " nets\n";
  double mark = now();
  auto lap = [&](const char *phase) {
    double end = now();
    cerr << "[phase] " << phase << " " << fixed << setprecision(3) << end - mark << " s\n";
    mark = end;
  };
  assignAccess();
  lap("assignAccess");
  construct(threads);
  lap("construct");
  brx::io::attachMacroLandings();
  lap("attachMacroLandings");
  fixMinArea();
  lap("minarea");
  fixR2();
  lap("r2fix");
  auditLayout();
  lap("physicalAudit");
  refine(seed);
  lap("refine");
  auditLayout();
  lap("physicalAudit");
  writeDef(doc, out);
  if (__gcov_init)
    return 0; // instrumented build: let exit handlers write the profile
  // The writer has closed and renamed the output. This one-shot CLI owns
  // the entire board until exit. Let the OS reclaim it in bulk.
  cout.flush();
  cerr.flush();
  std::fflush(nullptr);
  std::_Exit(EXIT_SUCCESS);
} catch (const exception &e) {
  cerr << "brx: " << e.what() << '\n';
  return 1;
}
