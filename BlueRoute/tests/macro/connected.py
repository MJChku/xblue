#!/usr/bin/env python3
# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
"""connected.py TECH.lef CELLS.lef... -- ROUTED.def

Every net of ROUTED.def with two or more terminals joins all of its
terminal pin shapes through its own routed metal (wires with their DEF
extensions, vias of the tech LEF or the DEF VIAS section, RECT patches),
by rectangle overlap per routing layer. Prints the open nets and exits 1
when there is any; a parse problem also exits nonzero.
Placements: orientations N, S, FN, FS (all the macro tests use).
"""
import re
import sys


def toks(text):
    return re.findall(r'\(|\)|;|[^\s();]+', text)


def lef(paths):
    dbu = None
    width, vias, macros = {}, {}, {}
    for path in paths:
        text = open(path, encoding='utf-8').read()
        text = re.sub(r'#[^\n]*', '', text)
        if m := re.search(r'DATABASE\s+MICRONS\s+(\d+)', text):
            dbu = int(m.group(1))
        for m in re.finditer(r'^LAYER\s+(\S+)(.*?)^END\s+\1', text, re.M | re.S):
            if w := re.search(r'^\s*WIDTH\s+([\d.]+)', m.group(2), re.M):
                width[m.group(1)] = float(w.group(1))
        for m in re.finditer(r'^VIA\s+(\S+)[^\n]*\n(.*?)^END\s+\1', text, re.M | re.S):
            shapes, layer = [], None
            for line in m.group(2).splitlines():
                w = line.replace(';', ' ').split()
                if w and w[0] == 'LAYER':
                    layer = w[1]
                elif w and w[0] == 'RECT':
                    shapes.append((layer, *map(float, w[1:5])))
            vias[m.group(1)] = ('um', shapes)
        for m in re.finditer(r'^MACRO\s+(\S+)(.*?)^END\s+\1', text, re.M | re.S):
            body = m.group(2)
            size = re.search(r'SIZE\s+([\d.]+)\s+BY\s+([\d.]+)', body)
            pins = {}
            for p in re.finditer(r'^\s*PIN\s+(\S+)(.*?)^\s*END\s+\1\s*$', body, re.M | re.S):
                shapes, layer = [], None
                for line in p.group(2).splitlines():
                    w = line.replace(';', ' ').split()
                    if w and w[0] == 'LAYER':
                        layer = w[1]
                    elif w and w[0] == 'RECT':
                        shapes.append((layer, *map(float, w[1:5])))
                pins[p.group(1)] = shapes
            macros[m.group(1)] = (float(size.group(1)), float(size.group(2)), pins)
    if dbu is None:
        raise SystemExit('connected.py: no DATABASE MICRONS in the LEFs')
    return dbu, width, vias, macros


def place(r, orient, at, size):
    layer, x1, y1, x2, y2 = r
    W, H = size
    if orient == 'N':
        a = (x1, y1, x2, y2)
    elif orient == 'S':
        a = (W - x2, H - y2, W - x1, H - y1)
    elif orient == 'FN':
        a = (W - x2, y1, W - x1, y2)
    elif orient == 'FS':
        a = (x1, H - y2, x2, H - y1)
    else:
        raise SystemExit(f'connected.py: orientation {orient} not supported')
    return (layer, at[0] + a[0], at[1] + a[1], at[0] + a[2], at[1] + a[3])


def main():
    args = sys.argv[1:]
    if '--' not in args:
        raise SystemExit(__doc__)
    i = args.index('--')
    dbu, width, vias, macros = lef(args[:i])
    text = open(args[i + 1], encoding='utf-8').read()
    if m := re.search(r'^VIAS\s+\d+\s*;(.*?)^END VIAS', text, re.M | re.S):
        for v in re.finditer(r'-\s+(\S+)(.*?);', m.group(1), re.S):
            shapes = [(lay, *map(int, xy)) for lay, *xy in
                      re.findall(r'RECT\s+(\S+)\s+\(\s*(-?\d+)\s+(-?\d+)\s*\)\s*\(\s*(-?\d+)\s+(-?\d+)\s*\)', v.group(2))]
            vias[v.group(1)] = ('dbu', shapes)
    comps = {}
    m = re.search(r'^COMPONENTS\s+\d+\s*;(.*?)^END COMPONENTS', text, re.M | re.S)
    for c in re.finditer(r'-\s+(\S+)\s+(\S+).*?\+\s+(?:PLACED|FIXED)\s+\(\s*(-?\d+)\s+(-?\d+)\s*\)\s+(\S+)', m.group(1)):
        comps[c.group(1)] = (c.group(2), (int(c.group(3)), int(c.group(4))), c.group(5))
    m = re.search(r'^NETS\s+\d+\s*;(.*?)^END NETS', text, re.M | re.S)
    opens, nets = [], 0
    for body in re.split(r'\n\s*-\s+', '\n' + m.group(1))[1:]:
        t = toks(body)
        name = t[0]
        terms, j = [], 1
        while j < len(t) and t[j] == '(':
            terms.append((t[j + 1], t[j + 2]))
            j += 4
        if len(terms) < 2:
            continue
        nets += 1
        groups = []
        for inst, pin in terms:
            if inst == 'PIN':
                raise SystemExit('connected.py: IO pins not supported')
            master, at, orient = comps[inst]
            W, H, pins = macros[master]
            groups.append([place((s[0], *(round(v * dbu) for v in s[1:])), orient, at, (round(W * dbu), round(H * dbu)))
                           for s in pins[pin]])
        # routed metal: statements separated by ROUTED/NEW
        k = t.index('ROUTED') if 'ROUTED' in t else len(t)
        stmts, cur = [], None
        for w in t[k:]:
            if w in ('ROUTED', 'NEW'):
                cur = []
                stmts.append(cur)
            elif w in (';', '+'):
                cur = None
            elif cur is not None:
                cur.append(w)
        for s in stmts:
            layer, rest = s[0], s[1:]
            if 'RECT' in rest:
                # LAYER ( x y ) RECT ( dx1 dy1 dx2 dy2 ): a patch at the anchor point, no wire
                r = rest.index('RECT')
                if rest[:r] != ['(', rest[1], rest[2], ')'] or len(rest) != r + 7 or rest[r + 1] != '(' or rest[r + 6] != ')':
                    raise SystemExit(f'connected.py: {name}: unsupported RECT statement {" ".join(s)}')
                x, y = int(rest[1]), int(rest[2])
                dx1, dy1, dx2, dy2 = (int(v) for v in rest[r + 2:r + 6])
                groups.append([(layer, x + dx1, y + dy1, x + dx2, y + dy2)])
                continue
            pts, extra, q = [], [], 0
            while q < len(rest):
                if rest[q] == '(':
                    e = q + 1
                    while rest[e] != ')':
                        e += 1
                    pts.append(rest[q + 1:e])
                    q = e + 1
                else:
                    extra.append(rest[q])
                    q += 1
            h = round(width[layer] * dbu) // 2
            prev = None
            for p in pts:
                x = prev[0] if p[0] == '*' else int(p[0])
                y = prev[1] if p[1] == '*' else int(p[1])
                ext = int(p[2]) if len(p) > 2 else h
                if prev is not None:
                    (ax, ay, ae), (bx, by, be) = prev, (x, y, ext)
                    if ax == bx:
                        lo, hi, el, eh = (ay, by, ae, be) if ay <= by else (by, ay, be, ae)
                        groups.append([(layer, ax - h, lo - el, ax + h, hi + eh)])
                    else:
                        lo, hi, el, eh = (ax, bx, ae, be) if ax <= bx else (bx, ax, be, ae)
                        groups.append([(layer, lo - el, ay - h, hi + eh, ay + h)])
                prev = (x, y, ext)
            if extra:
                unit, shapes = vias[extra[0]]
                x, y = prev[0], prev[1]
                sc = dbu if unit == 'um' else 1
                groups.append([(lay, x + round(a * sc), y + round(b * sc), x + round(c * sc), y + round(d * sc))
                               for lay, a, b, c, d in shapes])
        parent = list(range(len(groups)))

        def find(a):
            while parent[a] != a:
                parent[a] = parent[parent[a]]
                a = parent[a]
            return a
        rects = [(r, g) for g, rs in enumerate(groups) for r in rs]
        for a in range(len(rects)):
            ra, ga = rects[a]
            for b in range(a + 1, len(rects)):
                rb, gb = rects[b]
                if ra[0] == rb[0] and ra[1] <= rb[3] and rb[1] <= ra[3] and ra[2] <= rb[4] and rb[2] <= ra[4]:
                    parent[find(ga)] = find(gb)
        if len({find(g) for g in range(len(terms))}) > 1:
            opens.append(name)
    if nets == 0:
        raise SystemExit('connected.py: no multi-terminal net')
    if opens:
        print(f'{len(opens)} of {nets} nets open: ' + ' '.join(opens[:10]))
        sys.exit(1)
    print(f'{nets} nets connected')


main()
