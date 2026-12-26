#!/usr/bin/env python3
# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
"""widemetal.py --lef L [--lef L ...] --def D [--layer metal2] [--report R]

Wide routed metal of the regular nets on one layer: the parts of each net's
metal (wires, RECT patches, via landings) where a square of the layer's first
wide-metal width fits (morphological opening, as the FreePDK45 deck's
classify_by_width does), whose extent reaches the first parallel run length
of that row. Both numbers come from the layer's LEF SPACINGTABLE
PARALLELRUNLENGTH: the first WIDTH row above 0 and its first PRL above 0
(Nangate45 metal2: 0.09 um wide, 0.3 um long, which is the deck's METAL2.5
shape class). Such metal needs the row's wider spacing from other metal over a
long run. Prints one line per region and a summary 'wide N ndr M' (M of them
on nets with a NONDEFAULTRULE, which may ask for wide wires).
"""
import argparse, re, sys
import numpy as np


def tokens(path):
    with open(path, encoding='utf-8') as f:
        for line in f:
            line = line.split('#', 1)[0]
            yield from line.replace(';', ' ; ').split()


def read_lef(paths, layer):
    width, row, table = None, None, []  # table: (row width, first PRL > 0, its spacing)
    vias = {}  # name -> list of rects (x1,y1,x2,y2) in um on `layer`
    for p in paths:
        t = list(tokens(p))
        i = 0
        while i < len(t):
            if t[i] == 'LAYER' and i + 1 < len(t) and t[i + 1] == layer and (i == 0 or t[i - 1] != 'END'):
                j = i + 2
                while j < len(t) and not (t[j] == 'END' and t[j + 1] == layer):
                    if t[j] == 'WIDTH' and t[j - 1] in (';', layer) and width is None:
                        width = float(t[j + 1])
                    if t[j] == 'PARALLELRUNLENGTH':
                        k, prl = j + 1, []
                        while t[k] != 'WIDTH':
                            prl.append(float(t[k])); k += 1
                        rows = []
                        while t[k] == 'WIDTH':
                            w = float(t[k + 1]); sp = [float(x) for x in t[k + 2:k + 2 + len(prl)]]
                            rows.append((w, sp)); k += 2 + len(prl)
                        c = next((c for c in range(len(prl)) if prl[c] > 0), None)
                        if c is not None:
                            table.extend((w, prl[c], sp[c]) for w, sp in rows)
                    j += 1
                i = j
            elif t[i] == 'VIA' and i + 1 < len(t) and t[i - 1] != 'END':
                name, j, cur, rects = t[i + 1], i + 2, None, []
                while j < len(t) and not (t[j] == 'END' and t[j + 1] == name):
                    if t[j] == 'LAYER':
                        cur = t[j + 1]
                    elif t[j] == 'RECT' and cur == layer:
                        rects.append(tuple(float(x) for x in t[j + 1:j + 5]))
                    j += 1
                vias[name] = rects
                i = j
            else:
                i += 1
    # the narrowest row wider than the layer's WIDTH (a nominal-width row
    # restates the default spacing), wherever WIDTH stands in the layer
    if width is not None:
        wider = [r for r in table if r[0] > width + 1e-9]
        row = min(wider) if wider else None
    if width is None or row is None:
        sys.exit(f'widemetal: no WIDTH or wide PRL row for {layer} in the LEF')
    return width, row, vias


def read_def(path, layer, lefvias, width_um):
    t = list(tokens(path))
    units, i = 1000, 0
    vias, ndrw, nets = {}, {}, {}
    while i < len(t):
        k = t[i]
        if k == 'UNITS':
            units = int(t[i + 3]); i += 4
        elif k == 'NONDEFAULTRULES':
            j = i + 1
            name = None
            while not (t[j] == 'END' and t[j + 1] == 'NONDEFAULTRULES'):
                if t[j] == '-':
                    name = t[j + 1]
                elif t[j] == 'LAYER' and t[j + 1] == layer and t[j + 2] == 'WIDTH':
                    ndrw[name] = int(t[j + 3])
                j += 1
            i = j + 2
        elif k == 'VIAS':
            j = i + 1
            while not (t[j] == 'END' and t[j + 1] == 'VIAS'):
                if t[j] == '-':
                    name, j = t[j + 1], j + 2
                    a = {}
                    rects = []
                    while t[j] != ';':
                        if t[j] == '+' and t[j + 1] == 'RECT' and t[j + 2] == layer:
                            x1, y1, x2, y2 = int(t[j + 4]), int(t[j + 5]), int(t[j + 8]), int(t[j + 9])
                            rects.append((x1, y1, x2, y2)); j += 11; continue
                        if t[j] == '+':
                            a[t[j + 1]] = []
                            key = t[j + 1]; j += 2
                            while t[j] not in ('+', ';'):
                                a[key].append(t[j]); j += 1
                            continue
                        j += 1
                    if 'VIARULE' in a:
                        cw, ch = map(int, a['CUTSIZE']); sx, sy = map(int, a['CUTSPACING'])
                        bot, cut, top = a['LAYERS']; e = list(map(int, a['ENCLOSURE']))
                        rows, cols = map(int, a.get('ROWCOL', ['1', '1']))
                        W = cols * cw + (cols - 1) * sx; H = rows * ch + (rows - 1) * sy
                        if bot == layer:
                            rects.append((-W // 2 - e[0], -H // 2 - e[1], W // 2 + e[0], H // 2 + e[1]))
                        if top == layer:
                            rects.append((-W // 2 - e[2], -H // 2 - e[3], W // 2 + e[2], H // 2 + e[3]))
                    vias[name] = rects
                j += 1
            i = j + 2
        elif k == 'NETS' and t[i - 1] != 'END':
            j = i + 1
            while not (t[j] == 'END' and t[j + 1] == 'NETS'):
                if t[j] == '-':
                    name, j = t[j + 1], j + 2
                    rects, ndr, cur, pts, half, taper = [], None, None, [], 0, False
                    while t[j] != ';':
                        w = t[j]
                        if w == '+' and t[j + 1] == 'NONDEFAULTRULE':
                            ndr = t[j + 2]; j += 3; continue
                        if w in ('ROUTED', 'NEW', 'FIXED', 'COVER', 'NOSHIELD'):
                            cur, pts, taper = (t[j + 1] if t[j + 1] else None), [], False
                            j += 2
                            continue
                        if w == 'TAPER':
                            taper = True
                        # points on every layer: a via placed at a point of
                        # another layer (via1 written on metal1) lands here too
                        if cur is not None and w == '(':
                            x, y = t[j + 1], t[j + 2]
                            px = pts[-1][0] if x == '*' else int(x)
                            py = pts[-1][1] if y == '*' else int(y)
                            ww = ndrw.get(ndr) if ndr and not taper and ndr in ndrw else round(width_um * units)
                            hw = ww // 2
                            ext = hw
                            jj = j + 3
                            if t[jj] != ')':
                                ext = int(t[jj]); jj += 1
                            if pts and cur == layer:
                                (ax, ay, ae) = pts[-1]
                                if ax == px:
                                    rects.append((px - hw, min(ay, py) - (ae if ay < py else ext), px + hw,
                                                  max(ay, py) + (ext if py > ay else ae)))
                                else:
                                    rects.append((min(ax, px) - (ae if ax < px else ext), py - hw,
                                                  max(ax, px) + (ext if px > ax else ae), py + hw))
                            pts.append((px, py, ext))
                            j = jj + 1
                            continue
                        if cur == layer and w == 'RECT' and pts:
                            px, py, _ = pts[-1]
                            dx1, dy1, dx2, dy2 = int(t[j + 2]), int(t[j + 3]), int(t[j + 4]), int(t[j + 5])
                            rects.append((px + dx1, py + dy1, px + dx2, py + dy2)); j += 7; continue
                        if cur is not None and pts and (w in vias or w in lefvias):
                            px, py, _ = pts[-1]
                            if w in vias:
                                for r in vias[w]:
                                    rects.append((px + r[0], py + r[1], px + r[2], py + r[3]))
                            else:
                                for r in lefvias[w]:
                                    rects.append((px + round(r[0] * units), py + round(r[1] * units),
                                                  px + round(r[2] * units), py + round(r[3] * units)))
                        j += 1
                    if rects:
                        nets[name] = (rects, ndr)
                j += 1
            i = j + 2
        else:
            i += 1
    return units, nets


def wide_regions(rects, side):
    """Connected parts of the union of rects where a side x side square fits
    (opening): list of bounding boxes."""
    r = np.array(rects, dtype=np.int64)
    xs, ys = np.unique(r[:, [0, 2]]), np.unique(r[:, [1, 3]])
    if len(xs) < 2 or len(ys) < 2:
        return []
    C = np.zeros((len(xs), len(ys)), dtype=np.int64)
    i1, i2 = np.searchsorted(xs, r[:, 0]), np.searchsorted(xs, r[:, 2])
    j1, j2 = np.searchsorted(ys, r[:, 1]), np.searchsorted(ys, r[:, 3])
    np.add.at(C, (i1, j1), 1); np.add.at(C, (i2, j1), -1); np.add.at(C, (i1, j2), -1); np.add.at(C, (i2, j2), 1)
    cov = C.cumsum(0).cumsum(1)[:-1, :-1] > 0  # cell (i, j) = [xs[i], xs[i+1]] x [ys[j], ys[j+1]]
    P = np.zeros((cov.shape[0] + 1, cov.shape[1] + 1), dtype=np.int64)
    P[1:, 1:] = (~cov).cumsum(0).cumsum(1)
    X = np.unique(np.concatenate([xs, xs - side])); Y = np.unique(np.concatenate([ys, ys - side]))
    mx, my = (X[:-1] + X[1:]) / 2, (Y[:-1] + Y[1:]) / 2  # square lower-left inside each cell
    a0 = np.searchsorted(xs, mx, 'right') - 1; a1 = np.searchsorted(xs, mx + side, 'right') - 1
    b0 = np.searchsorted(ys, my, 'right') - 1; b1 = np.searchsorted(ys, my + side, 'right') - 1
    okx = (a0 >= 0) & (a1 < len(xs) - 1); oky = (b0 >= 0) & (b1 < len(ys) - 1)
    a0c, a1c = np.clip(a0, 0, len(xs) - 2), np.clip(a1, 0, len(xs) - 2)
    b0c, b1c = np.clip(b0, 0, len(ys) - 2), np.clip(b1, 0, len(ys) - 2)
    holes = (P[a1c + 1][:, b1c + 1] - P[a0c][:, b1c + 1] - P[a1c + 1][:, b0c] + P[a0c][:, b0c])
    fit = (holes == 0) & okx[:, None] & oky[None, :]
    boxes = [(int(X[a]), int(Y[b]), int(X[a + 1]) + side, int(Y[b + 1]) + side) for a, b in zip(*np.nonzero(fit))]
    # union-find over touching boxes
    parent = list(range(len(boxes)))
    def root(k):
        while parent[k] != k:
            parent[k] = parent[parent[k]]; k = parent[k]
        return k
    order = sorted(range(len(boxes)), key=lambda k: boxes[k][0])
    for n, k in enumerate(order):
        for m in order[n + 1:]:
            if boxes[m][0] > boxes[k][2]:
                break
            if boxes[m][1] <= boxes[k][3] and boxes[k][1] <= boxes[m][3]:
                parent[root(m)] = root(k)
    comp = {}
    for k, b in enumerate(boxes):
        c = comp.setdefault(root(k), list(b))
        c[0], c[1], c[2], c[3] = min(c[0], b[0]), min(c[1], b[1]), max(c[2], b[2]), max(c[3], b[3])
    return list(comp.values())


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--lef', action='append', required=True)
    ap.add_argument('--def', dest='deff', required=True)
    ap.add_argument('--layer', default='metal2')
    ap.add_argument('--report')
    a = ap.parse_args()
    width, (wide, prl, spacing), lefvias = read_lef(a.lef, a.layer)
    units, nets = read_def(a.deff, a.layer, lefvias, width)
    side, length = round(wide * units) - 1, round(prl * units)
    lines, n, nd = [], 0, 0
    for name in sorted(nets):
        rects, ndr = nets[name]
        for x1, y1, x2, y2 in wide_regions(rects, side):
            if max(x2 - x1, y2 - y1) >= length:
                n += 1; nd += ndr is not None
                lines.append(f'wide {name}{" ndr=" + ndr if ndr else ""} {x1 / units:g} {y1 / units:g} {x2 / units:g} {y2 / units:g}')
    lines.append(f'{a.layer}: width >= {wide:g} um and length >= {prl:g} um (LEF spacing {spacing:g} um): wide {n} ndr {nd}')
    out = '\n'.join(lines) + '\n'
    if a.report:
        with open(a.report, 'w', encoding='utf-8') as f:
            f.write(out)
    sys.stdout.write(out if len(lines) < 40 else '\n'.join(lines[:20] + ['...', lines[-1]]) + '\n')


if __name__ == '__main__':
    main()
