#!/usr/bin/env python3
"""Run an XBlue system (blocking mkTop, or non-blocking mkTopNB<k>) on programs,
with the invariant monitor on the non-blocking L1s.

    sys_nb.py --design mkTopNB2 [--programs add32,...] [--rand N] [--max-cycles C]

Verilator on the emitted SV plus the main-memory RAM (as in sys_cosim.py).
Reported per program: exit cycle and code, printed output (checked against
bsc's own simulator where it has a reference), and, for mkTopNB<k>, the
monitor's verdict and counts. The monitor (C++, on the L1s' dbg_* events):

* SWMR: per line, from fills, downgrades and evictions, at most one L1 holds
  it in M, and then no other L1 holds it at all (checked every cycle);
* data value: a golden memory, starting from the program image, takes every
  store when it performs in an L1 (the serialization point); every load that
  performs must read the golden value of its word at that moment, and the
  value answered to the core must be its last performed value;
* no lost or duplicated requests: the monitor keeps each L1's load and store
  queues in program order from the accept events; every perform, release and
  store must match them (a store the head of the store queue, a release a
  performed load at the head), and nothing may wait longer than --watchdog
  cycles.

--rand N adds N random two-core programs (randprog.py, seeds 1..N) that fight
over a few conflicting lines.
"""
from pathlib import Path
import argparse, json, re, subprocess, sys, time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import bsc_cosim as bc
import sys_cosim as sc

DBG = ['load', 'load_addr', 'load_val', 'store', 'store_addr', 'store_be', 'store_data', 'in', 'in_line',
       'in_state', 'evict', 'evict_line', 'alloc', 'replay', 'load_idx', 'acc_load', 'acc_store', 'acc_req',
       'release', 'rel_val']

def wrapper(top, nb):
    outs = [('mmio%d_valid' % i, 1) for i in (0, 1)] + [('mmio%d_byte_en' % i, 4) for i in (0, 1)] + \
           [('mmio%d_addr' % i, 32) for i in (0, 1)] + [('mmio%d_data' % i, 32) for i in (0, 1)] + \
           ([('dbg%d_%s' % (i, f), w) for i in (0, 1) for f, w in DBGW.items()] if nb else [])
    decl = ',\n  '.join(f'output logic [{w-1}:0] {n}' for n, w in outs)
    ports = ['.CLK(CLK)', '.RST_N(RST_N)', '.mem_rdata(mem_rdata)', '.mem_en(mem_en)', '.mem_we(mem_we)',
             '.mem_addr(mem_addr)', '.mem_wdata(mem_wdata)'] + [f'.{n}({n})' for n, w in outs]
    return f'''module W(input logic CLK, input logic RST_N,
  {decl});
  logic mem_en, mem_we; logic [25:0] mem_addr; logic [511:0] mem_wdata, mem_rdata;
  logic [511:0] RAM [0:(1<<26)-1];
  assign mem_rdata = RAM[mem_addr];
  always_ff @(posedge CLK) if (mem_en && mem_we) RAM[mem_addr] <= mem_wdata;
  {top}_xb dut ({", ".join(ports)});
endmodule
'''

DBGW = {'load': 1, 'load_addr': 32, 'load_val': 32, 'store': 1, 'store_addr': 32, 'store_be': 4,
        'store_data': 32, 'in': 1, 'in_line': 26, 'in_state': 2, 'evict': 1, 'evict_line': 26, 'alloc': 1,
        'replay': 1, 'load_idx': 2, 'acc_load': 1, 'acc_store': 1, 'acc_req': 68, 'release': 1, 'rel_val': 32}

MAIN = r'''
#include "VW.h"
#include "VW___024root.h"
#include "verilated.h"
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <string>
#include <fstream>
#include <unordered_map>
#include <deque>
static VW* tp;
static uint64_t cyc;
static std::unordered_map<uint32_t, uint32_t> golden;     // word address -> value
static std::unordered_map<uint32_t, int> lstate[2];        // line -> MSI state in each L1
static void load(const char* path) {
  auto& mem = tp->rootp->W__DOT__RAM;
  std::ifstream f(path); std::string line; uint64_t a = 0;
  while (std::getline(f, line)) {
    while (!line.empty() && (line.back() == '\r' || line.back() == ' ')) line.pop_back();
    if (line.empty()) continue;
    if (line[0] == '@') { a = strtoull(line.c_str() + 1, nullptr, 16); continue; }
    size_t n = line.size();
    for (int w = 0; w < 16; ++w) {
      uint32_t v = 0;
      for (int d = 0; d < 8; ++d) {
        long pos = (long)n - 1 - (w * 8 + d); if (pos < 0) break;
        char ch = line[pos];
        uint32_t x = (ch >= '0' && ch <= '9') ? ch - '0' : ((ch | 32) - 'a' + 10);
        v |= x << (4 * d);
      }
      mem[a][w] = v; golden[(uint32_t)(a * 16 + w)] = v;
    }
    ++a;
  }
}
static uint32_t gold(uint32_t word) { auto it = golden.find(word); return it == golden.end() ? 0 : it->second; }
struct Ld { uint32_t addr; bool done; uint32_t val; uint64_t since; };
struct St { uint32_t addr, be, data; uint64_t since; };
static std::deque<Ld> lq[2]; static std::deque<St> sq[2];
static uint64_t n_load[2], n_store[2], n_alloc[2], n_replay[2], n_release[2], n_evict[2], n_in[2], n_hitunder[2];
static int bad(const char* what, int core, uint64_t a = 0, uint64_t b = 0, uint64_t c = 0) {
  fprintf(stderr, "INVARIANT %s core=%d cycle=%llu %llx %llx %llx\n", what, core, (unsigned long long)cyc,
          (unsigned long long)a, (unsigned long long)b, (unsigned long long)c);
  return 1;
}
#ifdef MONITOR
#define D(i, f) (tp->dbg##i##_##f)
// the events of one L1 in its rules' order: fill/downgrade, store, eviction,
// load, release, accept
#define REPLAY(i, line) for (auto& l : lq[i]) if (l.done && (l.addr >> 6) == (uint32_t)(line)) l.done = false;
#define CORE(i) \
  if (D(i, in)) { ++n_in[i]; lstate[i][D(i, in_line)] = D(i, in_state); if (D(i, in_state) == 0) { REPLAY(i, D(i, in_line)) } } \
  if (D(i, store)) { ++n_store[i]; \
    if (sq[i].empty()) return bad("store-not-accepted", i, D(i, store_addr)); \
    St s = sq[i].front(); sq[i].pop_front(); \
    if (s.addr != D(i, store_addr) || s.be != D(i, store_be) || s.data != D(i, store_data)) return bad("store-order", i, s.addr, D(i, store_addr)); \
    if (lstate[i][s.addr >> 6] != 2) return bad("store-without-M", i, s.addr); \
    uint32_t w = s.addr >> 2, g = gold(w), m = 0; for (int k = 0; k < 4; ++k) if (s.be >> k & 1) m |= 0xffu << (8 * k); \
    golden[w] = (g & ~m) | (s.data & m); } \
  if (D(i, evict)) { ++n_evict[i]; lstate[i][D(i, evict_line)] = 0; REPLAY(i, D(i, evict_line)) } \
  if (D(i, alloc)) { ++n_alloc[i]; } \
  if (D(i, replay)) { ++n_replay[i]; } \
  if (D(i, load)) { ++n_load[i]; \
    unsigned k = D(i, load_idx); \
    if (k >= lq[i].size()) return bad("load-not-accepted", i, D(i, load_addr)); \
    if (lq[i][k].addr != D(i, load_addr)) return bad("load-slot", i, lq[i][k].addr, D(i, load_addr)); \
    if (lstate[i][D(i, load_addr) >> 6] == 0) return bad("load-without-copy", i, D(i, load_addr)); \
    if (D(i, load_val) != gold(D(i, load_addr) >> 2)) return bad("data-value", i, D(i, load_addr), D(i, load_val), gold(D(i, load_addr) >> 2)); \
    for (unsigned j = 0; j < k; ++j) if (!lq[i][j].done) { ++n_hitunder[i]; break; } \
    lq[i][k].done = true; lq[i][k].val = D(i, load_val); } \
  if (D(i, release)) { ++n_release[i]; \
    if (lq[i].empty() || !lq[i].front().done) return bad("release-without-performed-load", i); \
    if (lq[i].front().val != D(i, rel_val)) return bad("release-value", i, lq[i].front().val, D(i, rel_val)); \
    lq[i].pop_front(); } \
  if (D(i, acc_load)) { const auto& q = D(i, acc_req); lq[i].push_back({q[1], false, 0, cyc}); } \
  if (D(i, acc_store)) { const auto& q = D(i, acc_req); sq[i].push_back({q[1], q[2] & 0xf, q[0], cyc}); }
static bool tracing = getenv("NBTRACE") != nullptr;
#define T(i, f) (unsigned long long)D(i, f)
#define TRACE(i) \
  if (D(i, acc_load) || D(i, acc_store)) printf("%llu c%d accept %s %x\\n", (unsigned long long)cyc, i, D(i, acc_load) ? "load" : "store", D(i, acc_req)[1]); \
  if (D(i, load)) printf("%llu c%d load[%llu] %llx = %llx\\n", (unsigned long long)cyc, i, T(i, load_idx), T(i, load_addr), T(i, load_val)); \
  if (D(i, store)) printf("%llu c%d store %llx\\n", (unsigned long long)cyc, i, T(i, store_addr)); \
  if (D(i, in)) printf("%llu c%d line %llx -> %llu\\n", (unsigned long long)cyc, i, T(i, in_line), T(i, in_state)); \
  if (D(i, evict)) printf("%llu c%d evict %llx\\n", (unsigned long long)cyc, i, T(i, evict_line)); \
  if (D(i, alloc)) printf("%llu c%d alloc\\n", (unsigned long long)cyc, i); \
  if (D(i, release)) printf("%llu c%d release %llx\\n", (unsigned long long)cyc, i, T(i, rel_val));
static int monitor(uint64_t watchdog) {
  if (tracing) { TRACE(0) TRACE(1) }
  CORE(0)
  CORE(1)
  // SWMR on the lines whose state changed this cycle
  {
    uint32_t ls[2] = { (uint32_t)D(0, in_line), (uint32_t)D(1, in_line) };
    for (uint32_t l : ls) {
      int a = lstate[0][l], b = lstate[1][l];
      if ((a == 2 && b != 0) || (b == 2 && a != 0)) return bad("SWMR", -1, l, a, b);
    }
  }
  for (int i = 0; i < 2; ++i) {
    if (!lq[i].empty() && cyc - lq[i].front().since > watchdog) return bad("load-lost", i, lq[i].front().addr);
    if (!sq[i].empty() && cyc - sq[i].front().since > watchdog) return bad("store-lost", i, sq[i].front().addr);
  }
  return 0;
}
#endif
int main(int argc, char** argv) {
  Verilated::commandArgs(argc, argv);
  tp = new VW; VW& top = *tp; auto* r = top.rootp;
  const uint64_t maxc = argc > 1 ? strtoull(argv[1], nullptr, 0) : 3000000;
  const uint64_t watchdog = argc > 2 ? strtoull(argv[2], nullptr, 0) : 20000;
  load("memlines.vmh");
  std::string out; int code = -1, who = -1;
  for (cyc = 0; cyc < maxc; ++cyc) {
    top.CLK = 0; top.RST_N = cyc >= 3; top.eval();
    if (cyc >= 3) {
      for (int i = 0; i < 2; ++i) {
        bool v = i ? top.mmio1_valid : top.mmio0_valid;
        if (!v) continue;
        uint32_t be = i ? top.mmio1_byte_en : top.mmio0_byte_en;
        uint32_t a = i ? top.mmio1_addr : top.mmio0_addr, d = i ? top.mmio1_data : top.mmio0_data;
        if (be == 0xf && a == 0xf000fff4u) out += std::to_string((int32_t)d);
        if (a == 0xf000fff0u) out += (char)(d & 0xff);
        else if (a == 0xf000fff8u && code < 0) { code = d; who = i; }
      }
#ifdef MONITOR
      if (monitor(watchdog)) { printf("{\"cycles\": %llu, \"invariant\": false}\n", (unsigned long long)cyc); return 3; }
#endif
    }
    top.CLK = 1; top.eval();
    if (code >= 0) break;
  }
  FILE* o = fopen("xblue_out.txt", "wb"); fwrite(out.data(), 1, out.size(), o); fclose(o);
  printf("{\"cycles\": %llu, \"exit_core\": %d, \"exit_code\": %d", (unsigned long long)cyc, who, code);
#ifdef MONITOR
  printf(", \"invariant\": true");
  const char* names[] = {"loads", "stores", "allocs", "replays", "releases", "evictions", "fills_downgrades", "hit_under_miss"};
  uint64_t* vals[] = {n_load, n_store, n_alloc, n_replay, n_release, n_evict, n_in, n_hitunder};
  for (int k = 0; k < 8; ++k) printf(", \"%s\": [%llu, %llu]", names[k], (unsigned long long)vals[k][0], (unsigned long long)vals[k][1]);
#endif
  printf("}\n");
  return code < 0 ? 2 : 0;
}
'''

def build(design, lean, work, no_emit):
    work.mkdir(parents=True, exist_ok=True)
    dut = work / f'{design}_xb.sv'
    if not (no_emit and dut.exists()): dut = bc.emit(lean, f'XBlue.Examples.CcNoc.{design}.design', design, work)
    nb = design.startswith('mkTopNB')
    (work / 'W.sv').write_text(wrapper(design, nb))
    (work / 'main.cpp').write_text(MAIN)
    with (work / 'build.log').open('w') as log:
        try:
            bc.run(['verilator', '--cc', '--exe', '--build', '-j', '16', '-Wno-fatal', '-Wno-lint', '-Wno-style',
                    '--top-module', 'W', '-O3', '--no-timing', '--public-flat-rw', '--x-assign', 'fast', '--x-initial', 'fast',
                    '--Mdir', work / 'obj', '-CFLAGS', '-DMONITOR' if nb else '-DNOMON', dut, work / 'W.sv', work / 'main.cpp'],
                   stdout=log, stderr=subprocess.STDOUT)
        except subprocess.CalledProcessError:
            print((work / 'build.log').read_text()[-4000:]); raise

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--design', default='mkTopNB2')
    ap.add_argument('--programs', default=','.join(sc.PROGRAMS))
    ap.add_argument('--rand', type=int, default=0)
    ap.add_argument('--rand-ops', type=int, default=400)
    ap.add_argument('--prand', type=int, default=0)
    ap.add_argument('--max-cycles', type=int, default=3000000)
    ap.add_argument('--watchdog', type=int, default=20000)
    ap.add_argument('--no-emit', action='store_true')
    ap.add_argument('--no-build', action='store_true')
    a = ap.parse_args()
    lean = 'Examples.CcNoc.TopNB' if a.design.startswith('mkTopNB') else 'Examples.CcNoc.Top'
    work = bc.SCRATCH / 'nb' / a.design
    if not a.no_build: build(a.design, lean, work, a.no_emit)
    progs = [p for p in a.programs.split(',') if p]
    progs += [f'rand{s}' for s in range(1, a.rand + 1)] + [f'prand{s}' for s in range(1, a.prand + 1)]
    results = {}
    for p in progs:
        run = work / 'run' / p
        run.mkdir(parents=True, exist_ok=True)
        sc.prepare(p, run, a.rand_ops)
        t0 = time.time()
        r = subprocess.run([str(work / 'obj' / 'VW'), str(a.max_cycles), str(a.watchdog)], cwd=run,
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        res = {'returncode': r.returncode, 'seconds': round(time.time() - t0, 2)}
        if r.stdout.strip(): res.update(json.loads(r.stdout.strip().splitlines()[-1]))
        out = (run / 'xblue_out.txt').read_bytes().decode('latin-1') if (run / 'xblue_out.txt').exists() else ''
        ref = sc.ref_output(p, bc.SCRATCH / 'ref')
        res['output_matches_bluesim'] = None if ref is None else out == ref
        if 'rand' not in p or r.returncode: res['stderr'] = r.stderr[-300:]
        results[p] = res
        print(p, json.dumps(res), flush=True)
    path = work / 'results.json'
    old = json.loads(path.read_text()) if path.exists() else {}
    old.update(results)
    path.write_text(json.dumps(old, indent=2) + '\n')

if __name__ == '__main__':
    main()
