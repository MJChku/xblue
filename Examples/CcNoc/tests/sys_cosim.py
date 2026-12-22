#!/usr/bin/env python3
"""Run the whole system, bsc's Verilog and the XBlue port side by side.

    sys_cosim.py [--programs add32,multicore32,...] [--max-cycles N] [--no-emit]

One Verilator build holds both models: bsc's mktop_pipelined and the XBlue
design XBlue.Examples.CcNoc.mkTop (emitted by the verified lowering). For
each program (the repo's test/ and testMultiCore/ hex files, turned into
mem.vmh and memlines.vmh as the repo's scripts do) both are reset together
and run until a core writes the exit MMIO register (the original's $finish).
Every cycle:

* each core's MMIO request (fire, byte enables, address, data) must be equal:
  that is what the program prints, and when it stops;
* every register the two designs share by name (bsc's hierarchical name with
  `.` as `_`: node0_cacheD_mshr, router0_inputBuffer_0_ff_head,
  core0_rv_core_pc, ...) must be equal after the clock edge; the pairs come
  from Verilator's model of both.

Reported per program: the printed output, the exit cycle and code, the number
of register pairs compared, and whether the output matches bsc's own
simulator (Bluesim) on the same program (`--ref`, from the original repo's
flow). Build products: /tmp/xblue/ccnoc-build/sys/.
"""
from pathlib import Path
import argparse, json, os, re, subprocess, sys, time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import bsc_cosim as bc

SCRATCH = bc.SCRATCH
SRC = bc.SRC
WORK = SCRATCH / 'sys'
LIBV = bc.BSC.parent.parent / 'lib' / 'Verilog'
# BRAM2BELoad.v with its RAM clamped to 2^20 entries: Verilator refuses the
# 2^30 entries of the original top's `bram`, which nothing ever accesses
PATCH = WORK / 'libpatch'

def build_bsc():
    vdir = WORK / 'bsc'; vdir.mkdir(parents=True, exist_ok=True)
    if not (vdir / 'mktop_pipelined.v').exists():
        bc.run([bc.BSC] + bc.BSC_FLAGS + ['-verilog', '-vdir', vdir, '-bdir', vdir, '-info-dir', vdir,
                '-p', f'{SRC}:+', '-g', 'mktop_pipelined', '-u', SRC / 'top_pipelined.bsv'], cwd=vdir)
    return bc.strip_displays(vdir)

SYS = '''module Sys(input logic CLK, input logic RST_N,
  output logic mmio0_valid, output logic [3:0] mmio0_byte_en, output logic [31:0] mmio0_addr, output logic [31:0] mmio0_data,
  output logic mmio1_valid, output logic [3:0] mmio1_byte_en, output logic [31:0] mmio1_addr, output logic [31:0] mmio1_data);
  mktop_pipelined bscref (.CLK(CLK), .RST_N(RST_N));
  // the XBlue port's main memory: a RAM of 2^26 lines answering the request
  // registered in the previous cycle (BRAM1Load's timing)
  logic mem_en, mem_we; logic [25:0] mem_addr; logic [511:0] mem_wdata, mem_rdata;
  logic [511:0] RAM [0:(1<<26)-1];
  assign mem_rdata = RAM[mem_addr];
  always_ff @(posedge CLK) if (mem_en && mem_we) RAM[mem_addr] <= mem_wdata;
  mkTop_xb dut (.CLK(CLK), .RST_N(RST_N), .mem_rdata(mem_rdata), .mem_en(mem_en), .mem_we(mem_we),
    .mem_addr(mem_addr), .mem_wdata(mem_wdata), .mmio0_valid(mmio0_valid), .mmio0_byte_en(mmio0_byte_en),
    .mmio0_addr(mmio0_addr), .mmio0_data(mmio0_data), .mmio1_valid(mmio1_valid), .mmio1_byte_en(mmio1_byte_en),
    .mmio1_addr(mmio1_addr), .mmio1_data(mmio1_data));
endmodule
'''

REF = 'Sys__DOT__bscref__DOT__'
DUT = 'Sys__DOT__dut__DOT__core__DOT__'

def members(header):
    """(type, words, width, name) of every scalar or wide signal of the root class."""
    out = []
    for m in re.finditer(r'^\s*(?:VL_\w+\()?\s*(CData|SData|IData|QData|VlWide<(\d+)>)\s*/\*(\d+):(\d+)\*/\s*(\w+)\s*;', header, re.M):
        ty, words, hi, lo, name = m.groups()
        out.append((ty, int(words) if words else 0, int(hi) + 1, name))
    return out

def arrays(header):
    return {m.group(3): (m.group(1), int(m.group(2))) for m in re.finditer(r'VlUnpacked<([^,]+),\s*(\d+)>\s*(\w+);', header)}

# names whose values bsc and the port may legitimately disagree on (none so far)
SKIP = []

def pairs(header):
    sig = members(header)
    dut = {n[len(DUT):]: (t, wd, w, n) for t, wd, w, n in sig if n.startswith(DUT)}
    out = []
    for t, wd, w, n in sig:
        if not n.startswith(REF) or '__024' in n or 'WILL_FIRE' in n or 'CAN_FIRE' in n: continue
        norm = n[len(REF):].replace('__DOT__', '_')
        if norm in dut and dut[norm][2] == w and not any(re.fullmatch(p, norm) for p in SKIP):
            out.append((norm, wd, w, n, dut[norm][3]))
    return out

# Maybe-shaped registers (bsc CRegs and links, {valid, payload}): an invalid
# payload is a don't-care (bsc keeps `AAAA…` there), so it is compared only
# while the valid bit is set
GUARDED = [r'.*_rv', r'inflight_msg(_1)?', r'r[01]_link[13]']

def harness(prs, mainmem):
    cmp = []
    for i, (norm, wd, w, rn, dn) in enumerate(prs):
        if norm.endswith('cau_respQ_rv'):
            # CAUResp {valid[570], hitMiss, dstMSI, ldValue, clValid[533], cl[532:0]}:
            # the line `cl` is a don't-care unless clValid (bsc fills it from the
            # BRAM's output wire, the port from its FIFO)
            body = ' '.join(f'if (r->{rn}[{k}] != r->{dn}[{k}]) {{ fail("{norm}", {i}); return false; }}' for k in range(16, 18))
            cmp.append(f'  if (((r->{rn}[17] >> 26) & 1) != ((r->{dn}[17] >> 26) & 1)) {{ fail("{norm}", {i}); return false; }}\n'
                       f'  if ((r->{rn}[17] >> 26) & 1) {{ if (((r->{rn}[16] >> 21) & 1) != ((r->{dn}[16] >> 21) & 1)) {{ fail("{norm}", {i}); return false; }}\n'
                       f'    if (((r->{rn}[16] ^ r->{dn}[16]) & 0xffe00000u) || ((r->{rn}[17] ^ r->{dn}[17]) & 0x7ffffffu)) {{ fail("{norm}", {i}); return false; }}\n'
                       f'    if ((r->{rn}[16] >> 21) & 1) {{ for (int k = 0; k < 17; ++k) if (r->{rn}[k] != r->{dn}[k]) {{ fail("{norm}", {i}); return false; }} }} }}')
            continue
        if any(re.fullmatch(g, norm) for g in GUARDED):
            hi = w - 1
            vr = f'((r->{rn}[{hi // 32}] >> {hi % 32}) & 1)' if wd else f'((r->{rn} >> {hi}) & 1)'
            vd = f'((r->{dn}[{hi // 32}] >> {hi % 32}) & 1)' if wd else f'((r->{dn} >> {hi}) & 1)'
            body = (f'for (int k = 0; k < {wd}; ++k) if (r->{rn}[k] != r->{dn}[k]) {{ fail("{norm}", {i}); return false; }}'
                    if wd else f'if (r->{rn} != r->{dn}) {{ fail("{norm}", {i}); return false; }}')
            cmp.append(f'  if ({vr} != {vd}) {{ fail("{norm}", {i}); return false; }}\n  if ({vr}) {{ {body} }}')
            continue
        fifo = re.fullmatch(r'(.*)_data([01])_reg', norm)
        if fifo:
            # FIFO2's data registers hold don't-cares while their slot is empty
            # (bsc does not reset them; rules fire during reset)
            base = rn[:-len('data0_reg')]
            cond = f'r->{base}empty_reg' if fifo[2] == '0' else f'!r->{base}full_reg'
            body = (f'for (int k = 0; k < {wd}; ++k) if (r->{rn}[k] != r->{dn}[k]) {{ fail("{norm}", {i}); return false; }}'
                    if wd else f'if (r->{rn} != r->{dn}) {{ fail("{norm}", {i}); SHOW(r->{rn}, r->{dn}); return false; }}')
            cmp.append(f'  if ({cond}) {{ {body} }}')
            continue
        if wd:
            cmp.append(f'  for (int k = 0; k < {wd}; ++k) if (r->{rn}[k] != r->{dn}[k]) {{ fail("{norm}", {i}); return false; }}')
        else:
            cmp.append(f'  if (r->{rn} != r->{dn}) {{ fail("{norm}", {i}); SHOW(r->{rn}, r->{dn}); return false; }}')
    return '''#include "VSys.h"
#include "VSys___024root.h"
#include "verilated.h"
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <string>
#include <fstream>
static VSys* tp;
static uint64_t cyc;
static void fail(const char* n, int i) { fprintf(stderr, "MISMATCH cycle=%llu register=%s\\n", (unsigned long long)cyc, n); }
#define SHOW(a, b) fprintf(stderr, "  bsc=%llx xblue=%llx\\n", (unsigned long long)(a), (unsigned long long)(b))
static bool compare() {
  auto* r = tp->rootp;
''' + '\n'.join(cmp) + '''
  return true;
}
// memlines.vmh: 128 hex digits per line (word 0 rightmost), @ sets the line
static void load(const char* path) {
  auto& mem = tp->rootp->''' + mainmem + ''';
  std::ifstream f(path); std::string line; uint64_t a = 0;
  while (std::getline(f, line)) {
    while (!line.empty() && (line.back() == '\\r' || line.back() == ' ')) line.pop_back();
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
      mem[a][w] = v;
    }
    ++a;
  }
}
int main(int argc, char** argv) {
  Verilated::commandArgs(argc, argv);
  tp = new VSys; VSys& top = *tp; auto* r = top.rootp;
  const uint64_t maxc = argc > 1 ? strtoull(argv[1], nullptr, 0) : 3000000;
  const bool state = argc > 2 ? atoi(argv[2]) : 1;
  load("memlines.vmh");
  std::string out; int code = -1, who = -1; uint64_t mmios = 0; uint32_t cc = 0;
  for (cyc = 0; cyc < maxc; ++cyc) {
    top.CLK = 0; top.RST_N = cyc >= 3; top.eval();
    if (cyc >= 3) {
      // the MMIO requests of this cycle, before the edge
      bool rv[2] = { (bool)r->Sys__DOT__bscref__DOT__WILL_FIRE_RL_core0_requestMMIO,
                     (bool)r->Sys__DOT__bscref__DOT__WILL_FIRE_RL_core1_requestMMIO };
      bool dv[2] = { (bool)top.mmio0_valid, (bool)top.mmio1_valid };
      uint32_t dbe[2] = { top.mmio0_byte_en, top.mmio1_byte_en }, da[2] = { top.mmio0_addr, top.mmio1_addr },
               dd[2] = { top.mmio0_data, top.mmio1_data };
      for (int i = 0; i < 2; ++i) {
        // Mem {byte_en[67:64], addr[63:32], data[31:0]}
        auto& q = i == 0 ? r->Sys__DOT__bscref__DOT__core0_rv_core__024getMMIOReq : r->Sys__DOT__bscref__DOT__core1_rv_core__024getMMIOReq;
        uint32_t be = q[2] & 0xf, a = q[1], d = q[0];
        if (rv[i] != dv[i] || (rv[i] && (be != dbe[i] || a != da[i] || d != dd[i]))) {
          fprintf(stderr, "MMIO MISMATCH cycle=%llu core=%d ref=%d/%x/%08x/%08x dut=%d/%x/%08x/%08x\\n",
                  (unsigned long long)cyc, i, rv[i], be, a, d, dv[i], dbe[i], da[i], dd[i]);
          return 1;
        }
        if (!rv[i]) continue;
        ++mmios;
        if (be == 0xf && a == 0xf000fff4u) out += std::to_string((int32_t)d);
        if (a == 0xf000fff0u) out += (char)(d & 0xff);
        else if (a == 0xf000fff8u && code < 0) { code = d; who = i;
          cc = i == 1 ? r->Sys__DOT__bscref__DOT__core1_cycle_count : r->Sys__DOT__bscref__DOT__core0_cycle_count; }
      }
    }
    top.CLK = 1; top.eval();
    if (cyc >= 3 && state && !compare()) return 1;
    if (code >= 0) break;
  }
  FILE* o = fopen("xblue_out.txt", "wb"); fwrite(out.data(), 1, out.size(), o); fclose(o);
  printf("{\\"cycles\\": %llu, \\"exit_core\\": %d, \\"exit_code\\": %d, \\"core_cycle_count\\": %u, \\"mmio\\": %llu, \\"pairs\\": %d}\\n",
         (unsigned long long)cyc, who, code, cc, (unsigned long long)mmios, ''' + str(len(prs)) + ''');
  return code < 0 ? 2 : 0;
}
'''

def verilate(files, extra=()):
    obj = WORK / 'obj'
    with (WORK / 'build.log').open('w') as log:
        try:
            bc.run(['verilator', '--cc', '--exe', '--build', '-j', '16', '-Wno-fatal', '-Wno-lint', '-Wno-style',
                    '--top-module', 'Sys', '-O3', '--no-timing', '--public-flat-rw', '--x-assign', 'fast',
                    '--x-initial', 'fast', '--Mdir', obj, '-y', PATCH, '-y', LIBV, '-y', files[0].parent] + list(extra) +
                   [str(f) for f in files], stdout=log, stderr=subprocess.STDOUT)
        except subprocess.CalledProcessError:
            print((WORK / 'build.log').read_text()[-5000:]); raise
    return obj

PROGRAMS = ['add32', 'and32', 'or32', 'sub32', 'xor32', 'hello32', 'mul32', 'reverse32', 'thelie32', 'thuemorse32',
            'matmul32', 'buffer32', 'mc_hello_main32', 'mc_median_main32', 'multicore32', 'simple32', 'matmulmulti32']

def hexfile(p):
    for d in ('test/build', 'testMultiCore/build'):
        f = SCRATCH / 'orig' / d / f'{p}.hex'
        if f.exists(): return f
    raise FileNotFoundError(p)

def prepare(p, run, ops=400):
    """mem.vmh / memlines.vmh exactly as the repo's test.sh + arrange_mem.py make
    them; `rand<seed>` is a random two-core program (randprog.py)."""
    run.mkdir(parents=True, exist_ok=True)
    if p.startswith('rand') or p.startswith('prand'):
        hexf = run / f'{p}.hex'
        private = p.startswith('prand')
        subprocess.run([sys.executable, '-I', Path(__file__).resolve().parent / 'randprog.py', p[5 if private else 4:],
                        hexf, '--ops', str(ops)] + (['--private'] if private else []), check=True)
        lines = hexf.read_text().splitlines(True)
    else:
        lines = hexfile(p).read_text().splitlines(True)
    (run / 'mem.vmh').write_text(''.join(lines[:-1]))
    subprocess.run([sys.executable, '-I', SCRATCH / 'orig' / 'arrange_mem.py'], cwd=run, check=True)
    for f in ('zero.vmh', 'zero512.vmh'):
        (run / f).write_bytes((SRC / f).read_bytes())

def ref_output(p, refdir):
    f = Path(refdir) / f'{p}.stderr'
    if not f.exists(): return None
    t = f.read_bytes().decode('latin-1')
    t = t.replace('  \x1b[0;32mPASS\x1b[0m\n', '').replace('\x1b[0;31mFAIL\x1b[0m', 'FAIL')
    return t

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--programs', default=','.join(PROGRAMS))
    ap.add_argument('--max-cycles', type=int, default=3000000)
    ap.add_argument('--no-emit', action='store_true')
    ap.add_argument('--rand', type=int, default=0, help='also N random two-core programs (randprog.py)')
    ap.add_argument('--prand', type=int, default=0, help='also N random programs whose cores share no data')
    ap.add_argument('--no-build', action='store_true')
    ap.add_argument('--relink', action='store_true', help='only the C++ harness changed')
    ap.add_argument('--no-state', action='store_true', help='compare the MMIO stream only')
    ap.add_argument('--ref', default=str(SCRATCH / 'ref'))
    a = ap.parse_args()
    WORK.mkdir(parents=True, exist_ok=True)
    if not a.no_build:
        clean = build_bsc()
        dut = WORK / 'mkTop_xb.sv'
        if not (a.no_emit and dut.exists()): dut = bc.emit('Examples.CcNoc.Top', 'XBlue.Examples.CcNoc.mkTop.design', 'mkTop', WORK)
        (WORK / 'Sys.sv').write_text(SYS)
        files = [clean / 'mktop_pipelined.v', dut, WORK / 'Sys.sv']
        # first pass: the model alone, to learn the signal names
        hdr = WORK / 'obj' / 'VSys___024root.h'
        if not (hdr.exists() and hdr.stat().st_mtime > max(f.stat().st_mtime for f in files)):
            (WORK / 'main.cpp').write_text('int main() { return 0; }\n')
            verilate(files + [WORK / 'main.cpp'])
        obj = WORK / 'obj'
        header = (obj / 'VSys___024root.h').read_text()
        prs = pairs(header)
        arr = arrays(header)
        mainmem = [n for n, (t, sz) in arr.items() if n == 'Sys__DOT__RAM']
        assert len(mainmem) == 1, mainmem
        (WORK / 'pairs.json').write_text(json.dumps([p[0] for p in prs], indent=0))
        (WORK / 'main.cpp').write_text(harness(prs, mainmem[0]))
        if a.relink and (obj / 'VSys.mk').exists():
            bc.run(['make', '-j', '16', '-C', obj, '-f', 'VSys.mk', 'VSys'], stdout=subprocess.DEVNULL)
        else:
            verilate(files + [WORK / 'main.cpp'])
    results = {}
    progs = [x for x in a.programs.split(',') if x] + [f'rand{k}' for k in range(1, a.rand + 1)] + \
        [f'prand{k}' for k in range(1, a.prand + 1)]
    for p in progs:
        run = WORK / 'run' / p
        prepare(p, run)
        t0 = time.time()
        r = subprocess.run([str(WORK / 'obj' / 'VSys'), str(a.max_cycles), '0' if a.no_state else '1'],
                           cwd=run, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        dt = time.time() - t0
        res = {'returncode': r.returncode, 'seconds': round(dt, 2)}
        if r.stdout.strip(): res.update(json.loads(r.stdout.strip().splitlines()[-1]))
        out = (run / 'xblue_out.txt').read_bytes().decode('latin-1') if (run / 'xblue_out.txt').exists() else ''
        ref = ref_output(p, a.ref)
        res['output_matches_bluesim'] = None if ref is None else (out == ref.replace('  FAIL', 'FAIL') or out == ref)
        res['stderr'] = r.stderr[-400:]
        results[p] = res
        print(p, json.dumps(res), flush=True)
    (WORK / 'results.json').write_text(json.dumps(results, indent=2) + '\n')

if __name__ == '__main__':
    main()
