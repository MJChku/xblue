#!/usr/bin/env python3
# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
"""Rule probes: tiny DEFs checked by OpenROAD drt::check_drc (ASAP7), to calibrate exact rules.

    import probe
    r = probe.run([probe_a, probe_b, ...])   # each probe: list of (net, [items]), items in tile coords
    items: ('W', layer, x1, y1, x2, y2[, ext1, ext2])   wire (centre line, default width)
           ('V', via_name, x, y)                        via
           ('R', layer, x1, y1, x2, y2)                 rect patch
    -> r[i] = list of (type, layer, bbox) markers inside probe i's tile.
Tiles are TILE DBU apart; probe coordinates are relative to a tile origin that is on every track grid.
"""
import os
import re
import subprocess
import tempfile
from pathlib import Path

OR = os.environ.get('OPENROAD', 'openroad')
LEF = Path(os.environ.get('ASAP7_LEF_DIR', '.'))

TILE = int(os.environ.get("PROBE_TILE", 69120))   # lcm(36, 48, 64, 270) * 4: every track grid repeats
NDR = """NONDEFAULTRULES 1 ;
    - NDR2X
      + LAYER M1 WIDTH 18 SPACING 36
      + LAYER M2 WIDTH 18 SPACING 36
      + LAYER M3 WIDTH 18 SPACING 36
      + LAYER M4 WIDTH 24 SPACING 48
      + LAYER M5 WIDTH 24 SPACING 48
      + LAYER M6 WIDTH 32 SPACING 64
      + LAYER M7 WIDTH 32 SPACING 64
      + LAYER M8 WIDTH 40 SPACING 80
      + LAYER M9 WIDTH 40 SPACING 80
      + LAYER Pad WIDTH 40 SPACING 4000
    ;
END NONDEFAULTRULES
"""
TRACKS = """TRACKS X 16 DO {n7} STEP 64 LAYER M7 ;
TRACKS Y 16 DO {n7} STEP 64 LAYER M6 ;
TRACKS X 12 DO {n5} STEP 48 LAYER M5 ;
TRACKS Y 12 DO {n5} STEP 48 LAYER M4 ;
TRACKS X 9 DO {n3} STEP 36 LAYER M3 ;
""" + ''.join(f'TRACKS Y {o} DO {{n2}} STEP 270 LAYER M2 ;\n' for o in (45, 81, 117, 153, 189, 225, 270))


def build(probes, comps=None, ncols=None):
    ncols = ncols or max(1, int(len(probes) ** 0.5 + 0.999))
    nrows = (len(probes) + ncols - 1) // ncols
    W, H = ncols * TILE, nrows * TILE
    nets = {}
    origin = []
    for i, p in enumerate(probes):
        ox, oy = (i % ncols) * TILE + TILE // 2, (i // ncols) * TILE + TILE // 2
        origin.append((ox, oy))
        for net, items, *attr in p:
            key = f'p{i}_{net}'
            N = nets.setdefault(key, {'items': [], 'attr': attr[0] if attr else '', 'terms': []})
            for it in items:
                if it[0] == 'W':
                    _, lay, x1, y1, x2, y2, *ext = it
                    e1 = f' {ext[0]}' if ext and ext[0] is not None else ''
                    e2 = f' {ext[1]}' if len(ext) > 1 and ext[1] is not None else ''
                    N['items'].append(f'{lay} ( {ox + x1} {oy + y1}{e1} ) ( {ox + x2} {oy + y2}{e2} )')
                elif it[0] == 'V':
                    _, v, x, y = it
                    lay = {'VIA12': 'M1', 'VIA23': 'M2', 'VIA34': 'M3', 'VIA45': 'M4', 'VIA56': 'M5', 'VIA67': 'M6'}[v]
                    N['items'].append(f'{lay} ( {ox + x} {oy + y} ) {v}')
                elif it[0] == 'R':
                    _, lay, a, b, c, d = it
                    N['items'].append(f'{lay} ( {ox + a} {oy + b} ) RECT ( 0 0 {c - a} {d - b} )')
                elif it[0] == 'T':     # terminal: (inst, pin)
                    N['terms'].append(f'( {it[1]} {it[2]} )')
    L = ['VERSION 5.8 ;', 'DIVIDERCHAR "/" ;', 'BUSBITCHARS "[]" ;', 'DESIGN probe ;', 'UNITS DISTANCE MICRONS 1000 ;',
         f'DIEAREA ( 0 0 ) ( {W} {H} ) ;']
    L.append(TRACKS.format(n7=W // 64 + 1, n5=W // 48 + 1, n3=W // 36 + 1, n2=H // 270 + 1))
    g = 570
    L.append(f'GCELLGRID X 0 DO {W // g + 1} STEP {g} ;\nGCELLGRID Y 0 DO {H // g + 1} STEP {g} ;')
    L.append(NDR)
    comps = comps or []
    L.append(f'COMPONENTS {len(comps)} ;')
    for (name, master, i, x, y, o) in comps:
        ox, oy = origin[i]
        L.append(f'- {name} {master} + FIXED ( {ox + x} {oy + y} ) {o} ;')
    L.append('END COMPONENTS')
    L.append(f'NETS {len(nets)} ;')
    for k, N in nets.items():
        s = f'- {k} ' + ' '.join(N['terms'])
        if N['items']:
            s += '\n  + ROUTED ' + '\n    NEW '.join(N['items'])
        s += ' + USE SIGNAL'
        if N['attr'] == 'ndr':
            s += ' + NONDEFAULTRULE NDR2X'
        L.append(s + ' ;')
    L.append('END NETS\nEND DESIGN\n')
    return '\n'.join(L), origin, ncols


def run(probes, comps=None, keep=None, threads=8):
    txt, origin, ncols = build(probes, comps)
    d = Path(keep) if keep else Path(tempfile.mkdtemp(prefix='probe_', dir=os.environ.get('PROBE_TMP', '/tmp/claude-1012')))
    d.mkdir(parents=True, exist_ok=True)
    (d / 'p.def').write_text(txt)
    (d / 'p.tcl').write_text(f'set_thread_count {threads}\nread_lef {LEF}/asap7_tech_1x_201209.lef\n'
                             f'read_lef {LEF}/asap7sc7p5t_28_R_1x_220121a.lef\nread_def {d}/p.def\n'
                             f'drt::check_drc -output_file {d}/drc.rpt\n')
    r = subprocess.run([OR, '-no_init', '-exit', str(d / 'p.tcl')], capture_output=True, text=True)
    if 'ERROR' in r.stdout or r.returncode:
        raise SystemExit(r.stdout[-2000:] + r.stderr[-2000:])
    rpt = (d / 'drc.rpt').read_text() if (d / 'drc.rpt').exists() else ''
    out = [[] for _ in probes]
    for m in re.finditer(r'violation type: (.*?)\n\s*srcs:(.*?)\n\s*bbox = \(([\d.]+), ([\d.]+)\) - \(([\d.]+), ([\d.]+)\) on Layer (\S+)', rpt):
        t, srcs, a, b, c, e, lay = m.groups()
        x1, y1, x2, y2 = (int(round(float(v) * 1000)) for v in (a, b, c, e))
        cx, cy = (x1 + x2) // 2, (y1 + y2) // 2
        i = (cy // TILE) * ncols + cx // TILE
        if not 0 <= i < len(out):
            continue
        ox, oy = origin[i]
        out[i].append((t.strip(), lay, (x1 - ox, y1 - oy, x2 - ox, y2 - oy), srcs.strip()))
    return out
