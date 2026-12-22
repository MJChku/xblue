#!/usr/bin/env python3
"""Co-simulate an XBlue design against bsc's Verilog for the same BSV module.

    bsc_cosim.py --bsv FILE.bsv --top mkX --lean Examples.CcNoc.Foo \
                 --design XBlue.Examples.CcNoc.mkFooTest.design [--cycles N] [--seeds a,b,c]

bsc (with the original Makefile's flags) compiles `--top` from `--bsv`; the
XBlue design is emitted through the verified lowering (CcNoc/Emit.lean) with
bsc's port names. Verilator runs both in one miter on random stimulus:

* every `EN_m` is drawn at random and then masked by the reference's `RDY_m`,
  method by method in bsc's logical execution order for the module (so a
  method whose ready depends on an earlier method in the same cycle sees it),
  and never together with a method bsc says it conflicts with;
* argument inputs are random (rails, one-hot and random words);
* reset (`RST_N` low) for the first 3 cycles and every `--reset-every`;
* every output is compared before and after every rising edge: `RDY_*` and
  outputs without a ready always, a value output `x` whenever `RDY_x` is 1.

Build products go to /tmp/xblue/ccnoc-build/cosim/<top>/.
"""
from pathlib import Path
import argparse, hashlib, json, os, re, subprocess, sys

ROOT = Path(__file__).resolve().parents[4]
HERE = Path(__file__).resolve().parent
SCRATCH = Path(os.environ.get('CCNOC_SCRATCH', '/tmp/xblue/ccnoc-build'))
BSC = Path(os.environ.get('BSC', 'bsc'))
SRC = Path(os.environ.get('CCNOC_SRC', '/tmp/xblue/ccnoc-src'))
BSC_FLAGS = ['--aggressive-conditions', '-show-schedule', '-steps', '2000000']

def run(cmd, **kw):
    print('+', ' '.join(str(x) for x in cmd), flush=True)
    return subprocess.run([str(x) for x in cmd], check=True, **kw)

def bsc_verilog(bsv, top, work, extra_path=()):
    vdir = work / 'bsc'; vdir.mkdir(parents=True, exist_ok=True)
    path = ':'.join([str(Path(bsv).resolve().parent), str(SRC)] + [str(p) for p in extra_path] + ['+'])
    out = vdir / f'{top}.v'
    if not out.exists():
        run([BSC] + BSC_FLAGS + ['-verilog', '-vdir', vdir, '-bdir', vdir, '-info-dir', vdir,
             '-p', path, '-u', bsv], cwd=vdir)
    return out, vdir / f'{top}.sched'

DISPLAY = re.compile(r'// synopsys translate_off\n\s*always@\(negedge CLK\).*?// synopsys translate_on\n', re.S)

def strip_displays(vdir):
    """A copy of bsc's Verilog without its $display/$write/$finish blocks
    (simulation-only, `always@(negedge CLK)` between translate_off/on): some
    of the original's format strings do not match their arguments, which
    Verilator rejects, and printing is not hardware. Everything else,
    including the initial blocks, is kept."""
    out = vdir.parent / 'bsc_clean'; out.mkdir(exist_ok=True)
    for f in vdir.glob('*.v'):
        new = DISPLAY.sub('', f.read_text())
        if not (out / f.name).exists() or (out / f.name).read_text() != new:
            (out / f.name).write_text(new)
    return out

def bsc_ports(text, top):
    m = re.search(r'module\s+' + re.escape(top) + r'\s*\((.*?)\);(.*?)endmodule', text, re.S)
    order = [p.strip() for p in m[1].split(',') if p.strip()]
    decl = {}
    for d, hi, n in re.findall(r'^\s*(input|output)\s+(?:\[(\d+)\s*:\s*0\]\s*)?(\w+)\s*;', m[2], re.M):
        decl[n] = (d, int(hi) + 1 if hi else 1)
    return [(decl[n][0], n, decl[n][1]) for n in order]

def xb_ports(text, name):
    m = re.search(r'module\s+' + re.escape(name) + r'\s*\((.*?)\);', text, re.S)
    out = []
    for p in m[1].split(','):
        q = re.fullmatch(r'\s*(input|output)\s+(?:logic|wire)\s+(?:\[(\d+):0\]\s*)?(\w+)\s*', p)
        out.append((q[1], q[3], int(q[2]) + 1 if q[2] else 1))
    return out

def sched_info(sched):
    text = sched.read_text()
    order = re.search(r'Logical execution order:(.*?)(?:\n\n|\Z)', text, re.S)[1]
    order = [x.strip() for x in order.replace('\n', ' ').split(',') if x.strip()]
    conflicts = {}
    for blk in re.findall(r'Method: (\w+)\n(.*?)\n \n', text + '\n \n', re.S):
        name, body = blk
        c = re.search(r'Conflicts: ([^\n]*(?:\n\s+[^\n:]*)*)', body)
        conflicts[name] = [x.strip() for x in c[1].replace('\n', ' ').split(',')] if c else []
    return order, conflicts

def miter(ref, dut, ports, rdy_of):
    ins = [(n, w) for d, n, w in ports if d == 'input']
    outs = [(n, w) for d, n, w in ports if d == 'output']
    decl = lambda d, n, w: f'{d} logic ' + (f'[{w-1}:0] ' if w > 1 else '') + n
    L = ['module Miter(\n  ' + ',\n  '.join([decl('input', n, w) for n, w in ins] +
         ['output logic bad', 'output logic [31:0] bad_code'] +
         [decl('output', 'ref_' + n, w) for n, w in outs] + [decl('output', 'dut_' + n, w) for n, w in outs]) + '\n);']
    conn = lambda pre: ', '.join([f'.{n}({n})' for n, w in ins] + [f'.{n}({pre}{n})' for n, w in outs])
    L += [f'{ref} reference ( {conn("ref_")} );', f'{dut} candidate ( {conn("dut_")} );',
          'always_comb begin', '  bad = 0; bad_code = 0;']
    for i, (n, w) in reversed(list(enumerate(outs, 1))):
        guard = f'ref_{rdy_of[n]} && ' if n in rdy_of else ''
        L.append(f'  if ({guard}ref_{n} != dut_{n}) begin bad = 1; bad_code = {i}; end')
    return '\n'.join(L + ['end', 'endmodule']) + '\n'

def word(n, w, pre):
    return f'top.{pre}_{n}' if w <= 64 else f'top.{pre}_{n}[0] | (uint64_t(top.{pre}_{n}[{(w-1)//32}]) << 32)'

def harness(top, ports, order, conflicts, args):
    ins = [(n, w) for d, n, w in ports if d == 'input' and n not in ('CLK', 'RST_N')]
    outs = [n for d, n, w in ports if d == 'output']
    ens = {n[3:]: n for n, w in ins if n.startswith('EN_')}
    never = set(args.never.split(',')) if args.never else set()
    meth = [m for m in order if m in ens and ens[m] not in never]
    meth += [m for m in ens if m not in meth and ens[m] not in never]
    prob = dict(kv.split('=') for kv in args.prob.split(',')) if args.prob else {}
    L = ['#include "VMiter.h"', '#include "VMiter___024root.h"', '#include "verilated.h"', '#include <cstdint>', '#include <cstdio>', '#include <cstdlib>',
         'static uint64_t s;', 'static uint64_t rng() { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s; }',
         'int main(int argc, char **argv) { Verilated::commandArgs(argc, argv); VMiter top;',
         'const uint64_t cycles = argc > 1 ? strtoull(argv[1], nullptr, 0) : 100000;',
         'const uint64_t seed = argc > 2 ? strtoull(argv[2], nullptr, 0) : 1; s = seed ? seed : 1;',
         f'const uint64_t reset_every = {args.reset_every};',
         'const char* outs[] = {"none",' + ','.join(f'"{n}"' for n in outs) + '};',
         'uint64_t fires[%d] = {0};' % max(1, len(meth)),
         'auto dump = [&]() {' + ''.join(f'fprintf(stderr, "  {n}: ref=%llx dut=%llx\\n", (unsigned long long)({word(n, w, "ref")}), (unsigned long long)({word(n, w, "dut")}));' for n, w in [(n, w) for d, n, w in ports if d == 'output']) + '};',
         'auto check = [&](uint64_t c, const char* ph) { top.eval(); if (top.bad) { fprintf(stderr, "FAIL ' + top +
         ' seed=%llu cycle=%llu phase=%s output=%s\\n", (unsigned long long)seed, (unsigned long long)c, ph, outs[top.bad_code]); dump(); return false; } return true; };',
         'for (uint64_t c = 0; c < cycles; ++c) {', 'top.CLK = 0;',
         'top.RST_N = !(c < 3 || (reset_every && c % reset_every == 0));']
    # arrays of the XBlue port that stand for bsc registers with a reset value
    # of zero (cache metadata): cleared while reset is asserted, as bsc's
    # registers are
    clears = []
    for spec in (args.reset_arrays.split(',') if args.reset_arrays else []):
        name, n = spec.split(':')
        clears.append(f'for (int k = 0; k < {n}; ++k) top.rootp->Miter__DOT__candidate__DOT__core__DOT__{name}[k] = 0;')
    # (after the reset edge: a rule firing during reset may still write an array,
    # where bsc's reset overrides the write to its registers)
    clear_after_edge = ('if (!top.RST_N) { ' + ' '.join(clears) + ' }') if clears else ''
    for n, w in ins:
        if n.startswith('EN_'): L.append(f'top.{n} = 0;'); continue
        if w <= 64:
            mask = f'0x{(1 << w) - 1:x}ULL'
            L.append(f'{{ uint64_t v = rng(); top.{n} = (c % 16 == 0 ? 0 : c % 16 == 1 ? {mask} : c % 16 == 2 ? (1ULL << (rng() % {w})) : v) & {mask}; }}'
                     if w > 1 else f'top.{n} = rng() & 1;')
        else:
            for j in range((w + 31) // 32):
                mask = (1 << min(32, w - j * 32)) - 1
                L.append(f'top.{n}[{j}] = uint32_t(rng()) & 0x{mask:x}U;')
    specs = [('pool', x) for x in (args.pool.split(';') if args.pool else [])] + \
            [('choice', x) for x in (args.choice.split(';') if args.choice else [])]
    for kind, spec in specs:
        port, lo, width, n = spec.split(':'); lo, width = int(lo), int(width)
        w = dict(ins)[port]
        if kind == 'pool':
            # a field drawn from a pool of n values (fixed per seed): repeated addresses
            n = int(n)
            L.append(f'{{ static uint64_t pool_{port}_{lo}[{n}]; static bool init_{port}_{lo} = false;'
                     f' if (!init_{port}_{lo}) {{ for (int k = 0; k < {n}; ++k) pool_{port}_{lo}[k] = rng(); init_{port}_{lo} = true; }}'
                     f' uint64_t v = pool_{port}_{lo}[rng() % {n}];')
        else:
            vals = [int(v, 0) for v in n.split(',')]
            L.append(f'{{ static const uint64_t ch_{port}_{lo}[] = {{{",".join(str(v) for v in vals)}}};'
                     f' uint64_t v = ch_{port}_{lo}[rng() % {len(vals)}];')
        for b in range(width):
            bit = lo + b
            tgt = f'top.{port}' if w <= 64 else f'top.{port}[{bit // 32}]'
            sh = bit if w <= 64 else bit % 32
            typ = 'uint64_t' if w <= 64 else 'uint32_t'
            L.append(f' {tgt} = ({tgt} & ~({typ}(1) << {sh})) | ({typ}((v >> {b}) & 1) << {sh});')
        L.append('}')
    L.append('top.eval();')
    for i, m in enumerate(meth):
        p = float(prob.get(m, args.p))
        others = [ens[x] for x in conflicts.get(m, []) if x in ens and x != m and ens[x] not in never]
        cond = ' && '.join([f'!top.{o}' for o in others] + ([f'top.ref_RDY_{m}'] if f'RDY_{m}' in outs else []))
        L.append(f'if (top.RST_N && (rng() % 1000) < {int(p * 1000)}{" && " + cond if cond else ""}) {{ top.{ens[m]} = 1; top.eval(); fires[{i}]++; }}')
    L += ['if (c > 0 && !check(c, "low")) return 1;', 'top.CLK = 1; top.eval(); ' + clear_after_edge + ' if (!check(c, "rising")) return 1;', '}',
          'fprintf(stderr, "PASS ' + top + ' seed=%llu cycles=%llu outputs=' + str(len(outs)) + ' enables:", (unsigned long long)seed, (unsigned long long)cycles);']
    for i, m in enumerate(meth):
        L.append(f'fprintf(stderr, " {m}=%llu", (unsigned long long)fires[{i}]);')
    L += ['fprintf(stderr, "\\n"); return 0; }']
    return '\n'.join(L) + '\n'

def emit(lean, design, name, work):
    emit = work / 'Emit.lean'
    emit.write_text(f'import Examples.CcNoc.Emit\nimport {lean}\nset_option maxRecDepth 100000\n'
                    f'def main (args : List String) : IO Unit :=\n'
                    f'  IO.FS.writeFile (args.headD "out.sv") (XBlue.Examples.CcNoc.emitBsc {design} "{name}")\n')
    run(['lake', 'build', lean, 'Examples.CcNoc.Emit'], cwd=ROOT)
    out = work / f'{name}_xb.sv'
    run(['bash', '-c', f'ulimit -s unlimited; lake env lean -M 28672 --run {emit} {out}'], cwd=ROOT)
    return out

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--bsv', required=True); ap.add_argument('--top', required=True)
    ap.add_argument('--lean', required=True); ap.add_argument('--design', required=True)
    ap.add_argument('--cycles', type=int, default=100000); ap.add_argument('--seeds', default='1,42,20261114')
    ap.add_argument('--reset-every', type=int, default=997)
    ap.add_argument('--p', type=float, default=0.5, help='probability that a ready method is enabled')
    ap.add_argument('--prob', default='', help='per-method probabilities, m=p,...')
    ap.add_argument('--never', default='', help='EN_ inputs held low')
    ap.add_argument('--no-emit', action='store_true')
    ap.add_argument('--reset-arrays', default='', help='NAME:SIZE,... XBlue arrays cleared during reset')
    ap.add_argument('--choice', default='', help='PORT:LO:WIDTH:v1,v2,...;... draw input bits from the listed values')
    ap.add_argument('--pool', default='', help='PORT:LO:WIDTH:N;... draw input bits [LO, LO+WIDTH) from N values')
    a = ap.parse_args()
    work = SCRATCH / 'cosim' / a.top; work.mkdir(parents=True, exist_ok=True)
    ref, sched = bsc_verilog(Path(a.bsv).resolve(), a.top, work)
    dut = work / f'{a.top}_xb.sv'
    if not (a.no_emit and dut.exists()): dut = emit(a.lean, a.design, a.top, work)
    ports = bsc_ports(ref.read_text(), a.top)
    got = xb_ports(dut.read_text(), a.top + '_xb')
    if sorted(got) != sorted(ports):
        print('port mismatch\n  only in bsc:  ', sorted(set(ports) - set(got)), '\n  only in XBlue:', sorted(set(got) - set(ports)))
        sys.exit(1)
    names = {n for d, n, w in ports}
    rdy_of = {n: 'RDY_' + n for d, n, w in ports if d == 'output' and 'RDY_' + n in names}
    order, conflicts = sched_info(sched)
    (work / 'Miter.sv').write_text(miter(a.top, a.top + '_xb', ports, rdy_of))
    (work / 'main.cpp').write_text(harness(a.top, ports, order, conflicts, a))
    libv = BSC.parent.parent / 'lib' / 'Verilog'
    clean = strip_displays(ref.parent); ref = clean / ref.name
    with (work / 'build.log').open('w') as log:
        try:
            run(['verilator', '--cc', '--exe', '--build', '-j', '8', '-Wno-fatal', '-Wno-lint', '-Wno-style',
                 '--top-module', 'Miter', '-O3', '--no-timing', '--public-flat-rw', '--x-assign', 'fast', '--x-initial', 'unique',
                 '--Mdir', work / 'obj', '-y', libv, '-y', ref.parent, ref, dut, work / 'Miter.sv', work / 'main.cpp'],
                stdout=log, stderr=subprocess.STDOUT)
        except subprocess.CalledProcessError:
            print((work / 'build.log').read_text()[-6000:]); raise
    results = []
    for seed in [int(x) for x in a.seeds.split(',')]:
        r = subprocess.run([str(work / 'obj' / 'VMiter'), str(a.cycles), str(seed)], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
        print(r.stderr, end='', flush=True)
        if r.returncode: sys.exit(1)
        results.append({'seed': seed, 'cycles': a.cycles, 'log': r.stderr.strip()})
    sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
    (work / 'result.json').write_text(json.dumps({'top': a.top, 'design': a.design, 'runs': results,
        'outputs': sum(d == 'output' for d, n, w in ports), 'bsc_sha256': sha(ref), 'xblue_sha256': sha(dut)}, indent=2) + '\n')

if __name__ == '__main__':
    main()
