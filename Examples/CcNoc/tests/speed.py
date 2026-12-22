#!/usr/bin/env python3
"""Simulation speed of the stage-1 system, same program, same cycle count:

* Verilator on bsc's Verilog (mktop_pipelined; the original's display blocks
  stripped, as for the co-simulation),
* Verilator on the XBlue-emitted SV (mkTop and the main-memory RAM),
* xsim, XBlue's compiled rule-level simulator (tests/xsim_sys.py),
* Bluesim, bsc's own simulator (the repo's build; its $displays print to
  /dev/null: they cannot be turned off without editing the source).

    speed.py --programs mc_median_main32,thelie32,matmulmulti32

Each Verilator model is built with the same flags (-O3, no tracing, no
public signals) and its harness times only the clock loop, for exactly the
cycles the program takes (from the co-simulation). Results: <scratch>/speed.json.
"""
from pathlib import Path
import argparse, json, subprocess, sys, time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import bsc_cosim as bc
import sys_cosim as sc

W = bc.SCRATCH / 'speed'

HARNESS = r'''
#include "V%T%.h"
#include "verilated.h"
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <chrono>
#include <fstream>
#include <string>
%LOAD%
int main(int argc, char** argv) {
  Verilated::commandArgs(argc, argv);
  V%T%* tp = new V%T%; V%T%& top = *tp;
  const uint64_t n = strtoull(argv[1], nullptr, 0);
  %CALLLOAD%
  for (int c = 0; c < 3; ++c) { top.CLK = 0; top.RST_N = 0; top.eval(); top.CLK = 1; top.eval(); }
  auto t0 = std::chrono::steady_clock::now();
  for (uint64_t c = 3; c < n; ++c) { top.CLK = 0; top.RST_N = 1; top.eval(); top.CLK = 1; top.eval(); }
  double s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
  printf("{\"cycles\": %llu, \"seconds\": %.3f}\n", (unsigned long long)n, s);
  return 0;
}
'''

LOAD = r'''
#include "VW___024root.h"
static void load(VW& top, const char* path) {
  auto& mem = top.rootp->W__DOT__RAM;
  std::ifstream f(path); std::string line; uint64_t a = 0;
  while (std::getline(f, line)) {
    while (!line.empty() && (line.back() == '\r' || line.back() == ' ')) line.pop_back();
    if (line.empty()) continue;
    if (line[0] == '@') { a = strtoull(line.c_str() + 1, nullptr, 16); continue; }
    size_t n = line.size();
    for (int w = 0; w < 16; ++w) { uint32_t v = 0;
      for (int d = 0; d < 8; ++d) { long pos = (long)n - 1 - (w * 8 + d); if (pos < 0) break;
        char ch = line[pos]; uint32_t x = (ch >= '0' && ch <= '9') ? ch - '0' : ((ch | 32) - 'a' + 10); v |= x << (4 * d); }
      mem[a][w] = v; }
    ++a; } }
'''

WRAP = '''module W(input logic CLK, input logic RST_N, output logic [3:0] o);
  logic mem_en, mem_we; logic [25:0] mem_addr; logic [511:0] mem_wdata, mem_rdata;
  logic [511:0] RAM [0:(1<<26)-1];
  initial $readmemh("memlines.vmh", RAM);   // as bsc's BRAM1Load loads it
  assign mem_rdata = RAM[mem_addr];
  always_ff @(posedge CLK) if (mem_en && mem_we) RAM[mem_addr] <= mem_wdata;
  logic v0, v1; logic [3:0] b0, b1; logic [31:0] a0, a1, d0, d1;
  mkTop_xb dut (.CLK(CLK), .RST_N(RST_N), .mem_rdata(mem_rdata), .mem_en(mem_en), .mem_we(mem_we),
    .mem_addr(mem_addr), .mem_wdata(mem_wdata), .mmio0_valid(v0), .mmio0_byte_en(b0), .mmio0_addr(a0),
    .mmio0_data(d0), .mmio1_valid(v1), .mmio1_byte_en(b1), .mmio1_addr(a1), .mmio1_data(d1));
  assign o = {v0, v1, a0[3], d1[0]};   // keep the outputs live
endmodule
'''

def build(name, top, files, load):
    d = W / name; d.mkdir(parents=True, exist_ok=True)
    h = HARNESS.replace('%T%', top).replace('%LOAD%', LOAD if load else '').replace(
        '%CALLLOAD%', 'load(top, "memlines.vmh");' if load else '')
    (d / 'main.cpp').write_text(h)
    with (d / 'build.log').open('w') as log:
        bc.run(['verilator', '--cc', '--exe', '--build', '-j', '16', '-Wno-fatal', '-Wno-lint', '-Wno-style',
                '--top-module', top, '-O3', '--no-timing', '--x-assign', 'fast', '--x-initial', 'fast',
                '-CFLAGS', '-O3 -march=native', '--Mdir', d / 'obj', '-y', sc.PATCH, '-y', sc.LIBV] +
               [str(f) for f in files] + [d / 'main.cpp'], stdout=log, stderr=subprocess.STDOUT)
    return d / 'obj' / f'V{top}'

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--programs', default='mc_median_main32,thelie32,matmulmulti32')
    ap.add_argument('--no-build', action='store_true')
    ap.add_argument('--cycles', default='mc_median_main32=38517,thelie32=54267,matmulmulti32=1343495',
                    help='program=cycles to its exit, from sys_cosim.py')
    a = ap.parse_args()
    W.mkdir(parents=True, exist_ok=True)
    cyc = {k: {'cycles': int(v)} for k, v in (kv.split('=') for kv in a.cycles.split(','))}
    clean = bc.SCRATCH / 'sys' / 'bsc_clean'
    if not a.no_build:
        (W / 'W.sv').write_text(WRAP)
        if not (W / 'bsc' / 'obj' / 'Vmktop_pipelined').exists(): build('bsc', 'mktop_pipelined', [clean / 'mktop_pipelined.v', clean / 'mkRouter.v', clean / 'mkCache.v',
              clean / 'mkpipelined.v', clean / 'mkCrossbarSwitch.v', clean / 'mkOutPortArbiter.v',
              clean / 'module_dir2Idx.v', clean / 'module_idx2Dir.v', clean / 'module_getReverseIdx.v'], False)
        build('xblue', 'W', [bc.SCRATCH / 'sys' / 'mkTop_xb.sv', W / 'W.sv'], False)
    out = json.loads((W / 'speed.json').read_text()) if (W / 'speed.json').exists() else {}
    for p in a.programs.split(','):
        n = cyc[p]['cycles']
        run = W / 'run' / p; sc.prepare(p, run)
        row = out.get(p, {})
        for name, exe in (('verilator_bsc', W / 'bsc' / 'obj' / 'Vmktop_pipelined'), ('verilator_xblue', W / 'xblue' / 'obj' / 'VW')):
            r = subprocess.run([str(exe), str(n)], cwd=run, capture_output=True, text=True)
            j = json.loads(r.stdout.strip().splitlines()[-1]); row[name] = round(j['cycles'] / j['seconds'])
        # Bluesim: the repo's binary, displays to /dev/null, wall time to $finish
        orig = bc.SCRATCH / 'orig'
        env = {'BLUESPECDIR': str(bc.BSC.parent.parent / 'lib'), 'PATH': f'{bc.BSC.parent}:/usr/bin:/bin'}
        for f in ('mem.vmh', 'memlines.vmh'): (orig / f).write_bytes((run / f).read_bytes())
        t = time.time()
        subprocess.run(['./top_pipelined'], cwd=orig, env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        row['bluesim'] = round(n / (time.time() - t))
        row['cycles'] = n
        out[p] = row
        print(p, json.dumps(row), flush=True)
        (W / 'speed.json').write_text(json.dumps(out, indent=2) + '\n')

if __name__ == '__main__':
    main()
