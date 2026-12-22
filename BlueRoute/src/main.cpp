// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/pipeline.hpp"
#include "brx/io/board_input.hpp"
#include "brx/physical.hpp"
namespace {
constexpr const char *usage =
    "brx --lef TECH.lef --lef CELLS.lef --def PLACED.def --out ROUTED.def [--threads N] [--seed S]";
unsigned number(const string &input) {
  unsigned value;
  auto [end, error] = from_chars(input.data(), input.data() + input.size(), value);
  if (error != errc{} || end != input.data() + input.size())
    throw invalid_argument("expected an unsigned integer, got " + input);
  return value;
}
} // namespace
int main(int argc, char **argv) try {
  if (argc == 2 && string(argv[1]) == "--help") {
    cout << usage << '\n';
    return 0;
  }
  vector<string> lefs;
  string def, out;
  unsigned threads = 1, seed = 701;
  set<string> seen;
  for (int i = 1; i < argc; ++i) {
    string flag = argv[i];
    if (i + 1 == argc)
      throw invalid_argument("missing value for " + flag);
    string value = argv[++i];
    if (flag != "--lef" && !seen.insert(flag).second)
      throw invalid_argument("duplicate " + flag);
    if (flag == "--lef")
      lefs.push_back(value);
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
  if (lefs.empty() || def.empty() || out.empty())
    throw invalid_argument(usage);
  if (!threads || threads > 128)
    throw invalid_argument("--threads must be in [1,128]");
  omp_set_dynamic(0);
  omp_set_num_threads(threads);
  double start = now();
  auto doc = brx::io::load(lefs, def);
  cerr << "[input] " << fixed << setprecision(3) << now() - start << " s, " << NETS.size() << " nets\n";
  assignAccess();
  construct(threads);
  brx::io::attachMacroLandings();
  fixMinArea();
  fixR2();
  auditLayout();
  refine(seed);
  auditLayout();
  writeDef(doc, out);
  return 0;
} catch (const exception &e) {
  cerr << "brx: " << e.what() << '\n';
  return 1;
}
