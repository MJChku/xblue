#!/usr/bin/env python3
"""The hand-optimized cores: emit through VB, co-simulate, measure.

    build.py NAME [--no-gen] [--no-cosim] [--no-ppa] [--cycles N] [--seeds a,b,c]

NAME is a key of MODULES (router, l2, l1, core). Steps:

1. `gen_<name>.py` (if it exists) writes `Opt/<X>Opt.sv`; otherwise that
   file is hand-written;
2. `lake exe vb emit` elaborates it with VB and prints VB's SV, inside the
   bsc-port shell (`CLK`, `RST_N`) -> <scratch>/<X>_opt_xb.sv;
3. (step 3 of the old flow, a Lean literal of the module, is package O1 of
   XBlue/PROOF-TODO.md)
4. opt_cosim.py: the VB-emitted SV against the lowered core (the emitted
   SV of the XBlue design that tests/bsc_cosim.py built), outputs and
   registers, 3 seeds x 100k cycles;
5. tests/ppa.py's Yosys flow on the same shell -> <scratch>/ppa.json.
"""
from pathlib import Path
import json, os, subprocess, sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SCRATCH = Path(os.environ.get('CCOPT_SCRATCH', '/tmp/xblue/ccopt'))
COSIM = Path(os.environ.get('CCNOC_SCRATCH', '/tmp/xblue/ccnoc-build')) / 'cosim'
sys.path.insert(0, str(HERE.parent / 'tests'))

# the stimulus of tests/bsc_cosim.py's runs of each module (biased instructions, address pools)
STIM = {
    'core': ['--choice', 'getIResp_a:0:7:3,19,23,35,51,55,99,103,111,115,19,51,3,35;getIResp_a:7:5:0,1,2,3,4;'
             'getIResp_a:15:5:0,1,2,3,4;getIResp_a:20:5:0,1,2,3,4;getIResp_a:12:3:0,1,2,4,5,6,7'],
    'l1': ['--choice', 'putFromProc_e:38:7:1,2,3;putFromProc_e:45:19:5,6,7,8;putFromProc_e:64:4:0,0,0,1,3,15,12;'
           'inEnqReq_m:2:7:1,2,3;inEnqReq_m:9:19:5,6,7,8;inEnqResp_m:515:7:1,2,3;inEnqResp_m:522:19:5,6,7,8',
           '--prob', 'EN_inEnqReq=0.05,EN_inEnqResp=0.1'],
    'l2': ['--pool', 'putFromProc_e:512:8:3;putFromProc_e:520:18:4'],
}

# name: (bsc top / cosim dir, Lean/SV stem, opt core module, lowered core module)
MODULES = {
    'router': ('mkRouter', 'RouterOpt', 'mkRouter_opt_core', 'mkRouter_rules_core'),
    'l2': ('mkCache', 'L2Opt', 'mkCache_opt_core', 'mkCache_rules_core'),
    'l1': ('mkL1Wrap', 'L1Opt', 'mkL1Wrap_opt_core', 'mkL1Wrap_rules_core'),
    'core': ('mkpipelined', 'CoreOpt', 'mkpipelined_opt_core', 'mkpipelined_rules_core'),
}

def shell(text, core, name):
    """bsc's port shell (`CLK`, active-low `RST_N`) around VB's emission of `core`."""
    import re
    body = text[text.index(f'module {core} ('):]
    header = body[:body.index(');')]
    ports = re.findall(r'(input|output) (?:wire|logic) (\[[^\]]*\] )?(\w+)', header)
    decls = ['input logic CLK', 'input logic RST_N'] + \
        [f'{d} logic {w or ""}{n}' for d, w, n in ports if n not in ('clk', 'rst')]
    conns = ['.clk(CLK)', '.rst(!RST_N)'] + [f'.{n}({n})' for _, _, n in ports if n not in ('clk', 'rst')]
    return (f'module {name} (\n  ' + ',\n  '.join(decls) + '\n);\n  ' + core + ' core (' +
            ', '.join(conns) + ');\nendmodule\n')

def run(cmd, **kw):
    print('+', ' '.join(str(c) for c in cmd), flush=True)
    return subprocess.run([str(c) for c in cmd], check=True, **kw)

def main():
    name = sys.argv[1]
    args = sys.argv[2:]
    opt = lambda f, d: args[args.index(f) + 1] if f in args else d
    top, stem, core, lowered = MODULES[name]
    SCRATCH.mkdir(parents=True, exist_ok=True)
    sv = HERE / f'{stem}.sv'
    gen = HERE / f'gen_{name}.py'
    if gen.exists() and '--no-gen' not in args:
        sv.write_text(subprocess.run([sys.executable, str(gen)], check=True, capture_output=True, text=True).stdout)
    out = SCRATCH / f'{top}_opt_xb.sv'
    core_sv = SCRATCH / f'{stem}_vb.sv'
    run(['lake', 'exe', 'vb', 'emit', sv, '--top', core, '--out', core_sv], cwd=ROOT)
    out.write_text(core_sv.read_text() + '\n' + shell(core_sv.read_text(), core, f'{top}_opt_xb'))
    ref = COSIM / top / f'{top}_xb.sv'
    if '--no-cosim' not in args:
        m = HERE / f'{stem}.map.json'
        run([sys.executable, HERE / 'opt_cosim.py', '--ref', ref, '--ref-top', lowered, '--dut', out, '--dut-top', core,
             '--cycles', opt('--cycles', '100000'), '--seeds', opt('--seeds', '1,42,20261114')] +
            (['--map', m] if m.exists() else []) + STIM.get(name, []))
    if '--no-ppa' not in args:
        import ppa
        res = SCRATCH / 'ppa.json'
        allr = json.loads(res.read_text()) if res.exists() else {}
        r = ppa.synth([out], f'{top}_opt_xb', f'opt.{top}')
        allr[top] = r
        res.write_text(json.dumps(allr, indent=1, sort_keys=True))
        print(f'{top} opt: {r}', flush=True)

if __name__ == '__main__':
    main()
