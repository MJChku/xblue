#!/usr/bin/env python3
"""Co-simulate a hand-optimized core against the lowered core it replaces.

    opt_cosim.py --ref LOWERED.sv --ref-top mkX_rules_core --dut OPT.sv --dut-top mkX_opt_core
                 [--map map.json] [--cycles N] [--seeds a,b,c] [--free P]

Both cores have the ports `clk`, `rst` and the module's own (the lowered
core's list is the reference; the optimized one must have the same). One
Verilator miter runs both on the same random inputs and checks, in every
cycle, before and after the rising edge:

* every output, bit for bit, whether or not its RDY is high (the
  equivalence to be proved is strict output equality);
* every register of the optimized core against the lowered register (or
  slice of one) it stands for: the same name, or `--map`'s
  {"opt_reg": ["lowered_reg", lsb]} (the state relation of the proof).

Inputs: random words (rails, one-hot and random values); each `EN_*` is
masked by its `RDY_*` (from the lowered core) except in "free" stretches
(`--free`, the fraction of 1000-cycle stretches where enables ignore RDY);
`rst` for the first 3 cycles and every 997. Build: <scratch>/opt-cosim/<dut-top>/.
"""
from pathlib import Path
import argparse, json, os, re, subprocess, sys

SCRATCH = Path(os.environ.get('CCOPT_SCRATCH', '/tmp/xblue/ccopt'))

def ports_of(text, top):
    m = re.search(r'module\s+' + re.escape(top) + r'\s*\((.*?)\);', text, re.S)
    out = []
    for p in m[1].split(','):
        q = re.fullmatch(r'\s*(input|output)\s+(?:logic\s+|wire\s+)?(?:\[(\d+):0\]\s*)?(\w+)\s*', p)
        out.append((q[1], q[3], int(q[2]) + 1 if q[2] else 1))
    return out

def regs_of(text, top):
    body = re.search(r'module\s+' + re.escape(top) + r'\b.*?endmodule', text, re.S)[0]
    regs = {}
    for w, names in re.findall(r'\b(?:reg|logic)\s+(?:\[(\d+):0\]\s*)?([\w\s,]+?);', body):
        for n in names.split(','):
            regs[n.strip()] = int(w) + 1 if w else 1
    # only names assigned in an always block are registers
    ff = set(re.findall(r'(\w+)\s*(?:\[[^\]]*\])?\s*<=', body))
    out = {n: w for n, w in regs.items() if n in ff}
    # arrays `logic [w-1:0] m [0:n-1]`: (w * n) bits, entry i at [w*i +: w]
    for w, n, d in re.findall(r'\b(?:reg|logic)\s+\[(\d+):0\]\s*(\w+)\s*\[0:(\d+)\];', body):
        out[n] = (int(w) + 1) * (int(d) + 1); MEMS[n] = int(w) + 1
    return out

MEMS = {}

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--ref', required=True); ap.add_argument('--ref-top', required=True)
    ap.add_argument('--dut', required=True); ap.add_argument('--dut-top', required=True)
    ap.add_argument('--map', default='')
    ap.add_argument('--cycles', type=int, default=100000); ap.add_argument('--seeds', default='1,42,20261114')
    ap.add_argument('--free', type=float, default=0.25)
    ap.add_argument('--p', type=float, default=0.5)
    ap.add_argument('--reset-every', type=int, default=997)
    ap.add_argument('--prob', default='', help='per-enable probabilities, EN_x=p,...')
    ap.add_argument('--choice', default='', help="PORT:LO:WIDTH:v1,v2,...;... (as tests/bsc_cosim.py)")
    ap.add_argument('--pool', default='', help="PORT:LO:WIDTH:N;... (as tests/bsc_cosim.py)")
    a = ap.parse_args()
    ref_t, dut_t = Path(a.ref).read_text(), Path(a.dut).read_text()
    ports = ports_of(ref_t, a.ref_top)
    dports = ports_of(dut_t, a.dut_top)
    if sorted(ports) != sorted(dports):
        sys.exit(f'port mismatch: {sorted(set(ports) ^ set(dports))}')
    mapping = json.loads(Path(a.map).read_text()) if a.map else {}
    rregs, dregs = regs_of(ref_t, a.ref_top), regs_of(dut_t, a.dut_top)
    pairs = []
    for n, w in sorted(dregs.items()):
        t, lo = mapping.get(n, [n, 0])
        if t not in rregs or lo + w > rregs[t]:
            sys.exit(f'register {n} ({w} bits): no lowered register {t}[{lo}+:{w}]')
        pairs.append((n, w, t, lo))
    covered = {}
    for n, w, t, lo in pairs: covered[t] = covered.get(t, 0) + w
    missing = [t for t, w in rregs.items() if covered.get(t, 0) != w]
    ins = [(n, w) for d, n, w in ports if d == 'input' and n not in ('clk', 'rst')]
    outs = [(n, w) for d, n, w in ports if d == 'output']
    work = SCRATCH / 'opt-cosim' / a.dut_top; work.mkdir(parents=True, exist_ok=True)
    decl = lambda d, n, w: f'{d} logic ' + (f'[{w-1}:0] ' if w > 1 else '') + n
    M = ['module Miter(\n  ' + ',\n  '.join([decl('input', 'clk', 1), decl('input', 'rst', 1)] +
         [decl('input', n, w) for n, w in ins] + ['output logic bad', 'output logic [31:0] bad_code'] +
         [decl('output', 'ref_' + n, w) for n, w in outs]) + '\n);']
    M += ['logic ' + (f'[{w-1}:0] ' if w > 1 else '') + 'dut_' + n + ';' for n, w in outs]
    conn = lambda pre: ', '.join(['.clk(clk)', '.rst(rst)'] + [f'.{n}({n})' for n, w in ins] + [f'.{n}({pre}{n})' for n, w in outs])
    M += [f'{a.ref_top} lowered ( {conn("ref_")} );', f'{a.dut_top} opt ( {conn("dut_")} );',
          'always_comb begin', '  bad = 0; bad_code = 0;']
    names = ['none']
    for n, w in outs:
        names.append('output ' + n)
        M.append(f'  if (ref_{n} != dut_{n}) begin bad = 1; bad_code = {len(names)-1}; end')
    for n, w, t, lo in pairs:
        names.append(f'register {n} = {t}[{lo}+:{w}]')
        sel = f'[{lo // MEMS[t]}]' if t in MEMS else ('' if rregs[t] == w else f'[{lo + w - 1}:{lo}]')
        M.append(f'  if (lowered.{t}{sel} != opt.{n}) begin bad = 1; bad_code = {len(names)-1}; end')
    M += ['end', 'endmodule']
    (work / 'Miter.sv').write_text('\n'.join(M) + '\n')
    en = [n for n, w in ins if n.startswith('EN_')]
    outn = {n for n, w in outs}
    C = ['#include "VMiter.h"', '#include "verilated.h"', '#include <cstdint>', '#include <cstdio>', '#include <cstdlib>',
         'static uint64_t s;', 'static uint64_t rng() { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s; }',
         'int main(int argc, char **argv) { Verilated::commandArgs(argc, argv); VMiter top;',
         'const uint64_t cycles = argc > 1 ? strtoull(argv[1], nullptr, 0) : 100000;',
         'const uint64_t seed = argc > 2 ? strtoull(argv[2], nullptr, 0) : 1; s = seed ? seed : 1;',
         'const char* what[] = {' + ','.join(json.dumps(x) for x in names) + '};',
         'uint64_t fired = 0, freec = 0;',
         'auto check = [&](uint64_t c, const char* ph) { top.eval(); if (top.bad) { fprintf(stderr, "FAIL seed=%llu cycle=%llu %s: %s\\n",'
         ' (unsigned long long)seed, (unsigned long long)c, ph, what[top.bad_code]); return false; } return true; };',
         'for (uint64_t c = 0; c < cycles; ++c) {',
         f'  bool free_ = ((c / 1000) * 2654435761ULL % 1000) < {int(a.free * 1000)}; if (free_) freec++;',
         '  top.clk = 0;',
         f'  top.rst = (c < 3 || c % {a.reset_every} == 0);']
    for n, w in ins:
        if n.startswith('EN_'): C.append(f'  top.{n} = 0;'); continue
        if w <= 64:
            mask = f'0x{(1 << w) - 1:x}ULL'
            C.append(f'  {{ uint64_t v = rng(); top.{n} = (c % 16 == 0 ? 0 : c % 16 == 1 ? {mask} : c % 16 == 2 ? (1ULL << (rng() % {w})) : v) & {mask}; }}'
                     if w > 1 else f'  top.{n} = rng() & 1;')
        else:
            for j in range((w + 31) // 32):
                mask = (1 << min(32, w - j * 32)) - 1
                C.append(f'  top.{n}[{j}] = uint32_t(rng()) & 0x{mask:x}U;')
    specs = [('pool', x) for x in (a.pool.split(';') if a.pool else [])] + \
            [('choice', x) for x in (a.choice.split(';') if a.choice else [])]
    for kind, spec in specs:
        port, lo, width, n = spec.split(':'); lo, width = int(lo), int(width)
        w = dict(ins)[port]
        if kind == 'pool':
            n = int(n)
            C.append(f'  {{ static uint64_t pool_{port}_{lo}[{n}]; static bool init_{port}_{lo} = false;'
                     f' if (!init_{port}_{lo}) {{ for (int k = 0; k < {n}; ++k) pool_{port}_{lo}[k] = rng(); init_{port}_{lo} = true; }}'
                     f' uint64_t v = pool_{port}_{lo}[rng() % {n}];')
        else:
            vals = [int(v, 0) for v in n.split(',')]
            C.append(f'  {{ static const uint64_t ch_{port}_{lo}[] = {{{",".join(str(v) for v in vals)}}};'
                     f' uint64_t v = ch_{port}_{lo}[rng() % {len(vals)}];')
        for b in range(width):
            bit = lo + b
            tgt = f'top.{port}' if w <= 64 else f'top.{port}[{bit // 32}]'
            sh = bit if w <= 64 else bit % 32
            typ = 'uint64_t' if w <= 64 else 'uint32_t'
            C.append(f'   {tgt} = ({tgt} & ~({typ}(1) << {sh})) | ({typ}((v >> {b}) & 1) << {sh});')
        C.append('  }')
    prob = dict(kv.split('=') for kv in a.prob.split(',')) if a.prob else {}
    C.append('  top.eval();')
    for n in en:
        rdy = 'RDY_' + n[3:]
        cond = f' && (free_ || top.ref_{rdy})' if rdy in outn else ''
        C.append(f'  if ((rng() % 1000) < {int(float(prob.get(n, a.p)) * 1000)}{cond}) {{ top.{n} = 1; top.eval(); fired++; }}')
    C += ['  if (!check(c, "before edge")) return 1;', '  top.clk = 1; if (!check(c, "after edge")) return 1;', '}',
          f'fprintf(stderr, "PASS {a.dut_top} seed=%llu cycles=%llu outputs={len(outs)} registers={len(pairs)} enables=%llu free-cycles=%llu\\n",'
          ' (unsigned long long)seed, (unsigned long long)cycles, (unsigned long long)fired, (unsigned long long)freec);',
          'return 0; }']
    (work / 'main.cpp').write_text('\n'.join(C) + '\n')
    if missing: print('lowered registers not (fully) related:', missing)
    import time; t0 = time.time()
    with (work / 'build.log').open('w') as log:
        r = subprocess.run(['verilator', '--cc', '--exe', '--build', '-j', '16', '-Wno-fatal', '-Wno-lint', '-Wno-style',
                            '--top-module', 'Miter', '-O3', '--no-timing', '--x-assign', 'fast', '--x-initial', 'unique',
                            '--Mdir', str(work / 'obj'), a.ref, a.dut, str(work / 'Miter.sv'), str(work / 'main.cpp')],
                           stdout=log, stderr=subprocess.STDOUT)
    # (Verilator 5.020 can abort while tearing down its thread pool after a
    # successful build: the binary is then complete)
    exe = work / 'obj' / 'VMiter'
    if r.returncode and not (exe.exists() and exe.stat().st_mtime > t0):
        print((work / 'build.log').read_text()[-4000:]); sys.exit(1)
    results = []
    for seed in [int(x) for x in a.seeds.split(',')]:
        r = subprocess.run([str(work / 'obj' / 'VMiter'), str(a.cycles), str(seed)], stdout=subprocess.DEVNULL,
                           stderr=subprocess.PIPE, text=True)
        print(r.stderr, end='', flush=True)
        results.append({'seed': seed, 'ok': r.returncode == 0, 'log': r.stderr.strip()})
    (work / 'result.json').write_text(json.dumps({'ref': a.ref_top, 'dut': a.dut_top, 'registers': len(pairs),
        'outputs': len(outs), 'unrelated': missing, 'runs': results}, indent=1) + '\n')
    sys.exit(0 if all(r['ok'] for r in results) else 1)

if __name__ == '__main__':
    main()
