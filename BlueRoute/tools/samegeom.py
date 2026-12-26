#!/usr/bin/env python3
# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
"""Do two routed DEFs carry the same metal? Per regular net and layer, the
union of every wire (width and end extension as in floatcheck.py), RECT
patch and via rectangle of A must equal that of B. Nets whose wiring text is
identical are not expanded when everything they refer to resolves the same
in both DEFs too (wire widths from the LEF or the net's NONDEFAULTRULE, the
rectangles of each via: DEF VIAS or LEF). Both DEFs must use the same UNITS
DISTANCE MICRONS. Reports per input the RECT patch count and each
net/layer whose union differs.

usage: samegeom.py --lef A.lef [--lef B.lef ...] --a base.def --b cand.def [--report out.txt]
Exit status 0 when every net's metal is the same, 1 otherwise.
"""
import argparse
import os
import sys
from collections import defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import floatcheck as F  # noqa: E402


def shapes(dfn, lef, ndr, items):
    width = dict(F.lef_width_dbu(dfn, lef))
    if ndr and ndr in dfn.ndr:
        width.update(dfn.ndr[ndr])
    out = defaultdict(list)
    for it in items:
        if it[0] == 'W':
            _, layer, w, pts = it
            hw = w if w is not None else width.get(layer, 0)
            h = hw // 2
            for (xa, ya, ea), (xb, yb, eb) in zip(pts, pts[1:]):
                ea = h if ea is None else ea
                eb = h if eb is None else eb
                if xa == xb:
                    lo, hi, elo, ehi = (ya, yb, ea, eb) if ya <= yb else (yb, ya, eb, ea)
                    out[layer].append((xa - h, lo - elo, xa + hw - h, hi + ehi))
                else:
                    lo, hi, elo, ehi = (xa, xb, ea, eb) if xa <= xb else (xb, xa, eb, ea)
                    out[layer].append((lo - elo, ya - h, hi + ehi, ya + hw - h))
        elif it[0] == 'R':
            out[it[1]].append(tuple(it[2:6]))
        else:
            _, vn, x, y, orient = it
            f = {'N': lambda a, b: (a, b), 'S': lambda a, b: (-a, -b), 'W': lambda a, b: (-b, a),
                 'E': lambda a, b: (b, -a), 'FN': lambda a, b: (-a, b), 'FS': lambda a, b: (a, -b),
                 'FW': lambda a, b: (b, a), 'FE': lambda a, b: (-b, -a)}[orient]
            for l, a, b, c, d in dfn.lefvia(vn):
                a2, b2, c2, d2 = F.xform_rect(f, a, b, c, d)
                out[l].append((x + a2, y + b2, x + c2, y + d2))
    return out


def resolved(dfn, lef, ndr, items):
    """What a net's wiring text refers to: per wire its width, per via its rectangles."""
    width = dict(F.lef_width_dbu(dfn, lef))
    if ndr and ndr in dfn.ndr:
        width.update(dfn.ndr[ndr])
    out = []
    for it in items:
        if it[0] == 'W':
            out.append(it[2] if it[2] is not None else width.get(it[1], 0))
        elif it[0] == 'V':
            out.append(tuple(dfn.lefvia(it[1])))
    return out


def canonical(rects):
    """The union as maximal horizontal slabs: ((y1, y2), x intervals)."""
    ys = sorted({v for r in rects for v in (r[1], r[3])})
    slabs = []
    for y1, y2 in zip(ys, ys[1:]):
        iv = sorted((r[0], r[2]) for r in rects if r[1] <= y1 and r[3] >= y2 and r[0] < r[2])
        merged = []
        for a, b in iv:
            if merged and a <= merged[-1][1]:
                merged[-1][1] = max(merged[-1][1], b)
            else:
                merged.append([a, b])
        key = tuple(map(tuple, merged))
        if slabs and slabs[-1][1] == key and slabs[-1][0][1] == y1:
            slabs[-1] = ((slabs[-1][0][0], y2), key)
        elif key:
            slabs.append(((y1, y2), key))
    return slabs


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--lef', action='append', required=True)
    ap.add_argument('--a', required=True)
    ap.add_argument('--b', required=True)
    ap.add_argument('--report')
    a = ap.parse_args()
    lef = F.Lef()
    for p in a.lef:
        lef.read(p)
    defs = []
    for p in (a.a, a.b):
        d = F.Def(lef)
        d.read(p)
        defs.append(d)
    if defs[0].units != defs[1].units:
        print('samegeom: UNITS DISTANCE MICRONS differ (%d, %d)' % (defs[0].units, defs[1].units))
        return 2
    nets = [{n[0]: n for n in d.nets} for d in defs]
    rects = [sum(1 for n in d.nets for it in n[3] if it[0] == 'R') for d in defs]
    lines, same, changed, differ = [], 0, 0, 0
    for name, na in nets[0].items():
        nb = nets[1].get(name)
        if nb is None:
            lines.append('MISSING %s in B' % name)
            differ += 1
            continue
        if na[3] == nb[3] and na[2] == nb[2] and \
                resolved(defs[0], lef, na[2], na[3]) == resolved(defs[1], lef, nb[2], nb[3]):
            same += 1
            continue
        changed += 1
        sa, sb = shapes(defs[0], lef, na[2], na[3]), shapes(defs[1], lef, nb[2], nb[3])
        bad = [l for l in sorted(set(sa) | set(sb)) if canonical(sa.get(l, [])) != canonical(sb.get(l, []))]
        if bad:
            differ += 1
            lines.append('DIFF %s layers=%s' % (name, ','.join(bad)))
    for name in nets[1]:
        if name not in nets[0]:
            lines.append('MISSING %s in A' % name)
            differ += 1
    summary = 'samegeom nets=%d text_same=%d text_changed=%d geometry_differs=%d rect_a=%d rect_b=%d' % (
        len(nets[0]), same, changed, differ, rects[0], rects[1])
    if a.report:
        with open(a.report, 'w', encoding='utf-8') as f:
            f.write('\n'.join(lines + [summary]) + '\n')
    for l in lines[:50]:
        print(l)
    print(summary)
    return 1 if differ else 0


if __name__ == '__main__':
    sys.exit(main())
