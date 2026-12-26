# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
"""Crop a placed (unrouted) DEF to a window: python3 crop.py IN OUT X0 Y0 X1 Y1 [LEF...]

Keeps components whose bounding box lies inside the window (sizes from the
LEFs' MACRO SIZE), rows and tracks clipped to it, special-net wires clipped to
it and special vias inside it, and every net with at least two pins on kept
components. IO pins, blockages and GCELLGRID are dropped. Everything is moved so the
window's lower-left corner is the origin. Used to make
tests/macro/ng45_{east,west}.def from ORFS nangate45 swerv_wrapper 5_1_grt.
"""
import math
import re
import sys

src, dst = sys.argv[1], sys.argv[2]
x0, y0, x1, y1 = (int(v) for v in sys.argv[3:7])
sizes = {}
for lef in sys.argv[7:]:
    name = None
    for line in open(lef, encoding='utf-8'):
        m = re.match(r'\s*MACRO\s+(\S+)', line)
        if m:
            name = m.group(1)
        m = re.match(r'\s*SIZE\s+([\d.]+)\s+BY\s+([\d.]+)', line)
        if m and name:
            sizes[name] = (float(m.group(1)), float(m.group(2)))
units = 1000
lines = open(src, encoding='utf-8').read().split('\n')
out = []
kept = set()
i = 0


def inside(x, y):
    return x0 <= x <= x1 and y0 <= y <= y1


def section(name):
    """Lines of a section from its header to its END line, both excluded."""
    global i
    body = []
    i += 1
    while not lines[i].startswith('END ' + name):
        body.append(lines[i])
        i += 1
    i += 1
    return body


def statements(body):
    """Join a section's lines into '- ... ;' statements."""
    cur = []
    for line in body:
        if line.lstrip().startswith('- ') and cur:
            yield ' '.join(cur)
            cur = []
        cur.append(line.strip())
    if cur:
        yield ' '.join(cur)


while i < len(lines):
    line = lines[i]
    if line.startswith('UNITS DISTANCE MICRONS'):
        units = int(line.split()[3])
        out.append(line)
    elif line.startswith('DIEAREA'):
        out.append(f'DIEAREA ( 0 0 ) ( {x1 - x0} {y1 - y0} ) ;')
    elif line.startswith('ROW '):
        t = line.split()
        ox, oy, n, step = int(t[3]), int(t[4]), int(t[7]), int(t[11])
        if y0 <= oy and oy + 2 * step < y1:
            k0 = max(0, math.ceil((x0 - ox) / step))
            k1 = min(n, (x1 - ox) // step - 2)  # whole sites inside the window
            if k1 > k0:
                t[3], t[4], t[7] = str(ox + k0 * step - x0), str(oy - y0), str(k1 - k0)
                out.append(' '.join(t))
    elif line.startswith('TRACKS '):
        t = line.split()
        start, n, step = int(t[2]), int(t[4]), int(t[6])
        lo, hi = (x0, x1) if t[1] == 'X' else (y0, y1)
        k0 = max(0, math.ceil((lo - start) / step))
        k1 = min(n - 1, (hi - start) // step)
        t[2], t[4] = str(start + k0 * step - lo), str(k1 - k0 + 1)
        out.append(' '.join(t))
    elif line.startswith('GCELLGRID'):
        pass
    elif line.startswith('COMPONENTS'):
        comps = []
        for s in statements(section('COMPONENTS')):
            m = re.match(r'- (\S+) (\S+) .*\+ (?:PLACED|FIXED) \( (-?\d+) (-?\d+) \) (\S+)', s)
            if not m:
                continue
            name, master, x, y, orient = m.group(1), m.group(2), int(m.group(3)), int(m.group(4)), m.group(5)
            w, h = sizes.get(master, (0, 0))
            if orient in ('E', 'W', 'FE', 'FW'):
                w, h = h, w
            if inside(x, y) and inside(x + round(w * units), y + round(h * units)):
                kept.add(name)
                comps.append(re.sub(r'\( (-?\d+) (-?\d+) \)', f'( {x - x0} {y - y0} )', s, count=1))
        out.append(f'COMPONENTS {len(comps)} ;')
        out += ['    ' + s for s in comps]
        out.append('END COMPONENTS')
        continue
    elif line.startswith(('PINS', 'BLOCKAGES')):
        section(line.split()[0])
        continue
    elif line.startswith('SPECIALNETS'):
        nets = []
        for s in statements(section('SPECIALNETS')):
            head = re.match(r'- (\S+)', s).group(1)
            parts = re.split(r'\s(?=\+ ROUTED |NEW )', s)
            pieces = []
            for p in parts[1:]:
                p = p.rstrip(' ;')
                m = re.match(r'(?:\+ ROUTED|NEW) (\S+) (\d+) \+ SHAPE (\S+) \( (-?\d+) (-?\d+) \) \( (\S+) (\S+) \)$', p)
                if m:
                    layer, width, shape = m.group(1), int(m.group(2)), m.group(3)
                    ax, ay = int(m.group(4)), int(m.group(5))
                    bx = ax if m.group(6) == '*' else int(m.group(6))
                    by = ay if m.group(7) == '*' else int(m.group(7))
                    h = width // 2
                    if ay == by:  # horizontal
                        if not (y0 + h <= ay <= y1 - h):
                            continue
                        a, b = max(min(ax, bx), x0), min(max(ax, bx), x1)
                        if a < b:
                            pieces.append(f'{layer} {width} + SHAPE {shape} ( {a - x0} {ay - y0} ) ( {b - x0} {ay - y0} )')
                    else:
                        if not (x0 + h <= ax <= x1 - h):
                            continue
                        a, b = max(min(ay, by), y0), min(max(ay, by), y1)
                        if a < b:
                            pieces.append(f'{layer} {width} + SHAPE {shape} ( {ax - x0} {a - y0} ) ( {ax - x0} {b - y0} )')
                    continue
                m = re.match(r'(?:\+ ROUTED|NEW) (\S+) (\d+) \+ SHAPE (\S+) \( (-?\d+) (-?\d+) \) (\S+)$', p)
                if m and inside(int(m.group(4)), int(m.group(5))):
                    pieces.append(f'{m.group(1)} {m.group(2)} + SHAPE {m.group(3)} '
                                  f'( {int(m.group(4)) - x0} {int(m.group(5)) - y0} ) {m.group(6)}')
            if pieces:
                body = f'- {head} + ROUTED ' + '\n      NEW '.join(pieces) + ' + USE ' + (
                    'POWER' if 'VDD' in head else 'GROUND') + ' ;'
                nets.append(body)
        out.append(f'SPECIALNETS {len(nets)} ;')
        out += ['    ' + s for s in nets]
        out.append('END SPECIALNETS')
        continue
    elif line.startswith('NETS'):
        nets = []
        for s in statements(section('NETS')):
            m = re.match(r'- (\S+)', s)
            pins = re.findall(r'\( (\S+) (\S+) \)', s)
            pins = [p for p in pins if p[0] in kept]
            if len(pins) >= 2:
                use = re.search(r'\+ USE (\S+)', s)
                nets.append(f'- {m.group(1)} ' + ' '.join(f'( {c} {p} )' for c, p in pins) +
                            (f' + USE {use.group(1)}' if use else '') + ' ;')
        out.append(f'NETS {len(nets)} ;')
        out += ['    ' + s for s in nets]
        out.append('END NETS')
        continue
    elif line.startswith('DESIGN '):
        out.append(line.replace(';', '').rstrip() + '_crop ;')
    else:
        out.append(line)
    i += 1
open(dst, 'w', encoding='utf-8').write('\n'.join(out))
print(f'{len(kept)} components', file=sys.stderr)
