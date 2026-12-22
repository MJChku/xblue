#!/usr/bin/env python3
"""Co-simulate a module in VB against Verilator on random inputs.

    cosim.py --top T [--cycles N] [--seed S] [--work DIR] [--emitted] [--lib DIR] FILE...

`vb sim` elaborates and flattens T from FILE..., simulates it from the
all-zero state on random inputs (clocks held 0, resets asserted for 4 cycles
and then with probability 1/64), and writes the inputs and its outputs per
cycle. A generated C++ harness drives the Verilator model of the same SV
(`-DSYNTHESIS`, `--x-assign 0 --x-initial 0`, so registers and memories also
start at 0) with the same inputs: set inputs, evaluate, record outputs, raise
and lower every clock. The two output traces are compared cycle by cycle.

With --emitted, Verilator runs the SV that VB emits for T (flattened) instead
of the original source: this checks the emitter against the semantics.
"""
import argparse, json, os, subprocess, sys, time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
VB = ROOT / '.lake' / 'build' / 'bin' / 'vb'


def ctype_words(w):
    return (w + 31) // 32


def harness(top, ports):
    ins, outs = ports['inputs'], ports['outputs']
    L = [f'#include "V{top}.h"', '#include "verilated.h"', '#include <cstdio>', '#include <cstdint>',
         '#include <cstdlib>', '#include <string>', '#include <fstream>', '#include <sstream>',
         'static int hv(char c){return c<=\'9\'?c-\'0\':(c|32)-\'a\'+10;}',
         'static void setw(uint32_t* w,int n,const std::string& h){for(int i=0;i<n;i++)w[i]=0;'
         'int b=0;for(int k=(int)h.size()-1;k>=0;k--,b+=4){if(b/32<n)w[b/32]|=(uint32_t)hv(h[k])<<(b%32);}}',
         'static void putw(FILE* f,const uint32_t* w,int n,int width){'
         'char buf[8192];int p=0;bool lead=true;for(int i=n*8-1;i>=0;i--){int d=(w[i/8]>>((i%8)*4))&15;'
         'if(i*4>=width)d=0;if(d==0&&lead&&i>0)continue;lead=false;buf[p++]="0123456789abcdef"[d];}buf[p]=0;fputs(buf,f);}',
         'int main(int argc,char** argv){',
         '  VerilatedContext* ctx=new VerilatedContext; ctx->commandArgs(argc,argv);',
         f'  V{top}* t=new V{top}{{ctx}};',
         '  std::ifstream in(argv[1]); FILE* out=fopen(argv[2],"w"); std::string line;']
    clocks = [p['name'] for p in ins if p['kind'] == 'clock']
    for c in clocks:
        L.append(f'  t->{c}=0;')
    L.append('  t->eval();')
    L.append('  while(std::getline(in,line)){ std::istringstream ss(line); std::string tok;')
    for p in ins:
        n, w = p['name'], p['width']
        L.append('    ss>>tok;')
        if p['kind'] == 'clock':
            continue
        if w <= 64:
            L.append(f'    t->{n}=(uint64_t)strtoull(tok.c_str(),0,16);')
        else:
            L.append(f'    setw((uint32_t*)t->{n}.data(),{ctype_words(w)},tok);')
    L.append('    t->eval();')
    for k, p in enumerate(outs):
        n, w = p['name'], p['width']
        if k:
            L.append('    fputc(\' \',out);')
        if w <= 64:
            L.append(f'    fprintf(out,"%llx",(unsigned long long)t->{n});')
        else:
            L.append(f'    putw(out,(const uint32_t*)t->{n}.data(),{ctype_words(w)},{w});')
    L.append('    fputc(\'\\n\',out);')
    for c in clocks:
        L.append(f'    t->{c}=1;')
    L.append('    t->eval();')
    for c in clocks:
        L.append(f'    t->{c}=0;')
    L.append('    t->eval();')
    L.append('  }')
    L.append('  fclose(out); t->final(); delete t; return 0; }')
    return '\n'.join(L) + '\n'


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--top', required=True)
    ap.add_argument('--cycles', type=int, default=10000)
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--work', default='/tmp/xblue/vb/cosim')
    ap.add_argument('--lib', action='append', default=[], help='Verilator -y directory')
    ap.add_argument('--emitted', action='store_true', help='run Verilator on VB-emitted SV')
    ap.add_argument('--vlopt', default='-O1', help='Verilator optimization flag')
    ap.add_argument('files', nargs='+')
    a = ap.parse_args()
    work = Path(a.work) / (a.top + ('_emitted' if a.emitted else ''))
    work.mkdir(parents=True, exist_ok=True)
    files = [str(Path(f).resolve()) for f in a.files]
    t0 = time.time()
    r = subprocess.run([str(VB), 'sim', '--top', a.top, '--cycles', str(a.cycles), '--seed', str(a.seed),
                        '--out', str(work)] + files, capture_output=True, text=True)
    if r.returncode:
        sys.exit('vb sim failed: ' + r.stderr)
    vb_msg = r.stdout.strip()
    t1 = time.time()
    ports = json.loads((work / 'ports.json').read_text())
    (work / 'harness.cpp').write_text(harness(a.top, ports))
    if a.emitted:
        emitted = work / f'{a.top}_vb.sv'
        r = subprocess.run([str(VB), 'emit', '--top', a.top, '--flat', '--out', str(emitted)] + files,
                           capture_output=True, text=True)
        if r.returncode:
            sys.exit('vb emit failed: ' + r.stderr)
        srcs, libs = [str(emitted)], []
    else:
        srcs, libs = [f for f in files if Path(f).stem == a.top] or files, a.lib
    cmd = ['verilator', '--cc', '--exe', '--build', '-j', '8', a.vlopt, '-DSYNTHESIS', '--x-assign', '0',
           '--x-initial', '0', '-Wno-fatal', '-Wno-lint', '-Wno-style', '--top-module', a.top,
           '-Mdir', str(work / 'obj'), str(work / 'harness.cpp')] + sum([['-y', l] for l in libs], []) + srcs
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode:
        sys.exit('verilator failed:\n' + r.stdout[-3000:] + r.stderr[-3000:])
    t2 = time.time()
    r = subprocess.run([str(work / 'obj' / f'V{a.top}'), str(work / 'stim.txt'), str(work / 'vl.txt')],
                       capture_output=True, text=True)
    if r.returncode:
        sys.exit('harness failed: ' + r.stderr)
    t3 = time.time()
    vb = (work / 'vb.txt').read_text().splitlines()
    vl = (work / 'vl.txt').read_text().splitlines()
    keep = [k for k, p in enumerate(ports['outputs']) if p['kind'] != 'clock']
    bad, first = 0, None
    for c, (x, y) in enumerate(zip(vb, vl)):
        xs, ys = x.split(' '), y.split(' ')
        diff = [ports['outputs'][k]['name'] for k in keep if xs[k] != ys[k]]
        if diff:
            bad += 1
            if first is None:
                first = (c, diff[:5])
    n = min(len(vb), len(vl))
    status = 'AGREE' if bad == 0 and n == a.cycles else 'DIFFER'
    print(f'{a.top}{" (emitted)" if a.emitted else ""}: {status} {n - bad}/{n} cycles, '
          f'{len(keep)} outputs, {len(ports["inputs"])} inputs; first mismatch {first}; '
          f'vb {t1 - t0:.1f}s, verilator build {t2 - t1:.1f}s, run {t3 - t2:.2f}s | {vb_msg}')
    sys.exit(0 if status == 'AGREE' else 1)


if __name__ == '__main__':
    main()
