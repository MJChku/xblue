#!/usr/bin/env python3
"""Yosys PPA of a bsc-compiled module and its XBlue port, by the same flow.

    ppa.py TOP [TOP ...]        (tops with a cosim build: mkRouter, mkCache, ...)
    ppa.py --pair NAME BSC_TOP BSC_DIR XB_SV XB_TOP

The flow is VB/tools/synth.py's (`synth -flatten` with its ABC step written out,
generic gates): logic cells (excluding flip-flops), flip-flop bits, the
longest combinational path in cells (`ltp -noff`), and the generic gates
before ABC. Memories are mapped to flip-flops on both sides (`memory_map`),
so a BRAM costs the same on both. bsc's side is its Verilog with its library
primitives (FIFO2.v, SizedFIFO.v, BRAM1Load.v, ...); display blocks are
already stripped (they are not hardware). Results: <scratch>/ppa/results.json.
"""
from pathlib import Path
import json, re, shutil, subprocess, sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import bsc_cosim as bc
sys.path.insert(0, str(bc.ROOT / 'tools'))
import synth as ts

OUT = bc.SCRATCH / 'ppa'; OUT.mkdir(parents=True, exist_ok=True)
LIBV = bc.BSC.parent.parent / 'lib' / 'Verilog'

def modules_used(files):
    text = '\n'.join(Path(f).read_text() for f in files)
    return set(re.findall(r'^\s*([A-Za-z]\w*)\s*(?:#\s*\(|\w+\s*\()', text, re.M))

def bsc_files(top, vdir):
    """The module, its synthesized children, and the library primitives they use."""
    files = [vdir / f'{top}.v']; seen = {top}
    while True:
        new = []
        for m in modules_used(files):
            if m in seen: continue
            seen.add(m)
            for d in (vdir, LIBV):
                if (d / f'{m}.v').exists(): new.append(d / f'{m}.v'); break
        if not new: break
        files += new
    return files

def synth(files, top, tag):
    """VB/tools/synth.py's flow, run in a directory of its own: yowasp's Yosys only
    sees the directory it runs in, so every file is copied there."""
    d = OUT / tag
    if d.exists(): shutil.rmtree(d)
    d.mkdir(parents=True)
    names = []
    for f in files:
        shutil.copy(f, d / Path(f).name); names.append(Path(f).name)
    # yosys evaluates $readmemh/$readmemb in initial blocks: the repo's zero files
    # (their bare `@` line is `@0` for Yosys's parser: the same contents)
    for f in ('zero.vmh', 'zero512.vmh'):
        if (bc.SRC / f).exists():
            (d / f).write_text(re.sub(r'^@\s*$', '@0', (bc.SRC / f).read_text(), flags=re.M))
    reads = '\n'.join(f'read_verilog -sv -defer {n}' for n in names)
    (d / 'run.ys').write_text(f"""{reads}
hierarchy -top {top}
proc; flatten; opt_clean
{ts.SYNTH.format(top=top, pre='pre.stat', abc='abc')}
opt_clean
tee -o post.stat stat
tee -o ltp.txt ltp -noff
""")
    r = subprocess.run([str(ts.YOSYS), '-q', '-s', 'run.ys'], cwd=d, capture_output=True, text=True, timeout=7200)
    if r.returncode:
        return {'error': (r.stderr or r.stdout)[-600:]}
    stat = (d / 'post.stat').read_text()
    cells = {c: int(n) for n, c in re.findall(r'^\s+(\d+)\s+(\$\S+)\s*$', stat, re.M) if c != '$scopeinfo'}
    ff = sum(n for c, n in cells.items() if 'DFF' in c or 'DLATCH' in c)
    logic = sum(n for c, n in cells.items() if not ('DFF' in c or 'DLATCH' in c))
    m = re.search(r'Longest topological path in \S+ \(length=(\d+)\)', (d / 'ltp.txt').read_text())
    pre = {c: int(n) for n, c in re.findall(r'^\s+(\d+)\s+(\$\S+)\s*$', (d / 'pre.stat').read_text(), re.M)}
    gates = sum(n for c, n in pre.items() if c.startswith('$_') and not ('DFF' in c or 'DLATCH' in c))
    return {'cells': logic, 'ff': ff, 'ltp': int(m[1]) if m else None, 'gates': gates}

def pair(name, bsc_top, vdir, xb_sv, xb_top):
    ref = synth(bsc_files(bsc_top, Path(vdir)), bsc_top, name + '.bsc')
    new = synth([Path(xb_sv)], xb_top, name + '.xblue')
    return {'bsc': ref, 'xblue': new}

def main():
    path = OUT / 'results.json'
    results = json.loads(path.read_text()) if path.exists() else {}
    args = sys.argv[1:]
    jobs = []
    if args and args[0] == '--pair':
        jobs.append(tuple(args[1:6]))
    else:
        for t in args:
            w = bc.SCRATCH / 'cosim' / t
            if not (w / 'bsc_clean').exists(): bc.strip_displays(w / 'bsc')
            jobs.append((t, t, w / 'bsc_clean', w / f'{t}_xb.sv', t + '_xb'))
    for name, bt, vd, sv, xt in jobs:
        r = pair(name, bt, vd, sv, xt)
        results[name] = r
        show = lambda x: x.get('error', '')[:200] if 'error' in x else \
            f"cells {x['cells']:>7}  ff {x['ff']:>7}  path {x['ltp']:>4}  gates {x['gates']:>7}"
        print(f'{name:<16} bsc   {show(r["bsc"])}\n{"":<16} XBlue {show(r["xblue"])}', flush=True)
        path.write_text(json.dumps(results, indent=1, sort_keys=True))

if __name__ == '__main__':
    main()
