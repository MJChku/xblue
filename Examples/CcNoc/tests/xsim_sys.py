#!/usr/bin/env python3
"""Simulation speed: the system under XBlue's compiled simulator (xsim), next to
Verilator on bsc's Verilog and on the XBlue-emitted SV.

    xsim_sys.py --design mkTop --program mc_median_main32 [--xsim DIR]

xsim (a separate tool, not in this release; --xsim points at it) turns
the rule design into C++ (one block per rule, in schedule order). The driver
here holds main memory (the design's mem_* port, as the Verilator testbenches
do), loads the program, runs to the exit MMIO write and reports cycles/s and
the printed output. Both models are built with clang++ -O3 -march=native.
"""
from pathlib import Path
import argparse, json, os, subprocess, sys, time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import bsc_cosim as bc
import sys_cosim as sc

DRIVER = r'''
#include "%H%"
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <string>
#include <fstream>
#include <vector>
#include <chrono>
using namespace xsim_%C%;
static std::vector<BV<512>> ram;
static void load(const char* path) {
  std::ifstream f(path); std::string line; uint64_t a = 0;
  while (std::getline(f, line)) {
    while (!line.empty() && (line.back() == '\r' || line.back() == ' ')) line.pop_back();
    if (line.empty()) continue;
    if (line[0] == '@') { a = strtoull(line.c_str() + 1, nullptr, 16); continue; }
    size_t n = line.size(); BV<512> v{};
    for (size_t d = 0; d < n && d < 128; ++d) {
      char ch = line[n - 1 - d];
      uint64_t x = (ch >= '0' && ch <= '9') ? ch - '0' : ((ch | 32) - 'a' + 10);
      v.w[d / 16] |= x << (4 * (d % 16));
    }
    ram[a] = v; ++a;
  }
}
int main(int argc, char** argv) {
  const uint64_t maxc = argc > 1 ? strtoull(argv[1], nullptr, 0) : 3000000;
  ram.resize(1u << 26);
  load("memlines.vmh");
  State& st = *new State(); Inputs& in = *new Inputs(); Outputs& out = *new Outputs();
  reset(st);
  std::string text; int code = -1; uint64_t c = 0;
  // the RAM answers last cycle's registered request (out.mem_* of the previous step)
  bool en = false, we = false; uint32_t addr = 0; BV<512> wdata{};
  auto t0 = std::chrono::steady_clock::now();
  for (c = 0; c < maxc; ++c) {
    if (en && we) ram[addr] = wdata;
    in.mem_rdata = ram[addr];
    step(st, in, out, true);
    // the request registered by this cycle (the RAM sees it next cycle)
    en = st.%EN%.w[0] & 1; we = st.%WE%.w[0] & 1; addr = st.%ADDR%.w[0]; wdata = st.%WDATA%;
    for (int i = 0; i < 2; ++i) {
      bool v = (i ? out.mmio1_valid : out.mmio0_valid).w[0] & 1;
      if (!v) continue;
      uint32_t be = (i ? out.mmio1_byte_en : out.mmio0_byte_en).w[0];
      uint32_t a = (i ? out.mmio1_addr : out.mmio0_addr).w[0], d = (i ? out.mmio1_data : out.mmio0_data).w[0];
      if (be == 0xf && a == 0xf000fff4u) text += std::to_string((int32_t)d);
      if (a == 0xf000fff0u) text += (char)(d & 0xff);
      else if (a == 0xf000fff8u && code < 0) code = d;
    }
    if (code >= 0) break;
  }
  double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
  FILE* o = fopen("xsim_out.txt", "wb"); fwrite(text.data(), 1, text.size(), o); fclose(o);
  printf("{\"cycles\": %llu, \"seconds\": %.3f, \"exit_code\": %d}\n", (unsigned long long)c, sec, code);
  return 0;
}
'''

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--design', default='mkTop')
    ap.add_argument('--lean', default='Examples.CcNoc.Top')
    ap.add_argument('--programs', default='mc_median_main32')
    ap.add_argument('--xsim', default='/tmp/xblue/ccnoc-xsim/tools/xsim')
    ap.add_argument('--no-gen', action='store_true')
    a = ap.parse_args()
    work = bc.SCRATCH / 'xsim' / a.design; work.mkdir(parents=True, exist_ok=True)
    xs = Path(a.xsim)
    if not (a.no_gen and (work / f'{a.design}.h').exists()):
        gen = work / 'Gen.lean'
        gen.write_text(f'import XBlue.Rule\nimport {a.lean}\n' + (xs / 'XSimGen.lean').read_text() +
                       f'\nunsafe def main (args : List String) : IO Unit := XSim.run XBlue.Examples.CcNoc.{a.design}.design "{a.design}" (args.headD ".")\n')
        t = time.time()
        bc.run(['bash', '-c', f'ulimit -s unlimited; lake env lean -M 28672 --run {gen} {work}'], cwd=bc.ROOT)
        print(f'xsim generation: {time.time() - t:.0f}s', flush=True)
    import re
    hdr = (work / f'{a.design}.h').read_text()
    field = lambda suffix: re.search(r'BV<\d+> (r\d+_\w*mainMem_bram_' + suffix + r');', hdr)[1]
    drv = DRIVER.replace('%H%', f'{a.design}.h').replace('%C%', a.design)
    for k, sfx in (('EN', 'mem_en'), ('WE', 'mem_we'), ('ADDR', 'mem_addr'), ('WDATA', 'mem_wdata')):
        drv = drv.replace(f'%{k}%', field(sfx))
    (work / 'driver.cpp').write_text(drv)
    bc.run(['clang++', '-O3', '-march=native', '-std=c++17', '-I', xs / 'runtime', '-I', work,
            work / 'driver.cpp', '-o', work / 'xsim'])
    for p in a.programs.split(','):
        run = work / 'run' / p
        sc.prepare(p, run)
        r = subprocess.run([str(work / 'xsim')], cwd=run, capture_output=True, text=True)
        res = json.loads(r.stdout.strip().splitlines()[-1])
        res['cycles_per_s'] = round(res['cycles'] / res['seconds'])
        ref = sc.ref_output(p, bc.SCRATCH / 'ref')
        out = (run / 'xsim_out.txt').read_bytes().decode('latin-1')
        res['output_matches_bluesim'] = None if ref is None else out == ref
        print(p, json.dumps(res), flush=True)

if __name__ == '__main__':
    main()
