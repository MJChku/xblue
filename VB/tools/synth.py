#!/usr/bin/env python3
"""Synthesize VB-emitted SystemVerilog with Yosys.

    synth.py --top T [--flat] [--work DIR] FILE...

Elaborates T from FILE... with VB, emits it (`vb emit`, hierarchical by
default), and runs Yosys (`read_verilog -sv; synth -top T; stat`). Reports
whether synthesis succeeded and the cell count. Yosys is the repo's
`tools/.venv/bin/yowasp-yosys` (the main checkout's when run from a
worktree).
"""
import argparse, re, subprocess, sys, time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
VB = ROOT / '.lake' / 'build' / 'bin' / 'vb'
YOSYS = next((p for p in [ROOT / 'tools' / '.venv' / 'bin' / 'yowasp-yosys',
                          Path.home() / 'xblue' / 'tools' / '.venv' / 'bin' / 'yowasp-yosys'] if p.exists()), None)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--top', required=True)
    ap.add_argument('--flat', action='store_true')
    ap.add_argument('--work', default='/tmp/xblue/vb/synth')
    ap.add_argument('files', nargs='+')
    a = ap.parse_args()
    work = Path(a.work)
    work.mkdir(parents=True, exist_ok=True)
    sv = work / f'{a.top}{"_flat" if a.flat else ""}_vb.sv'
    files = [str(Path(f).resolve()) for f in a.files]
    r = subprocess.run([str(VB), 'emit', '--top', a.top] + (['--flat'] if a.flat else []) +
                       ['--out', str(sv)] + files, capture_output=True, text=True)
    if r.returncode:
        sys.exit('vb emit failed: ' + r.stderr)
    script = work / f'{a.top}.ys'
    script.write_text(f'read_verilog -sv {sv.name}\nhierarchy -check -top {a.top}\nsynth -top {a.top}\nstat\n')
    t0 = time.time()
    r = subprocess.run([str(YOSYS), '-q', '-s', script.name, '-l', f'{a.top}.log'], cwd=work,
                       capture_output=True, text=True, timeout=7200)
    log = (work / f'{a.top}.log').read_text() if (work / f'{a.top}.log').exists() else ''
    cells = re.findall(r'^\s+(\d+)\s+cells\s*$', log, re.M) or re.findall(r'Number of cells:\s+(\d+)', log)
    ok = r.returncode == 0
    print(f'{a.top}{" (flat)" if a.flat else ""}: yosys {"OK" if ok else "FAILED"}, '
          f'{cells[-1] if cells else "?"} cells, {time.time() - t0:.1f}s, {sv.stat().st_size} bytes of SV'
          + ('' if ok else '\n' + (r.stderr or r.stdout)[-2000:]))
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
