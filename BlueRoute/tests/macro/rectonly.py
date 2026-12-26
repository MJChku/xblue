#!/usr/bin/env python3
# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
"""rectonly.py TECH.lef ROUTED.def: no two wires of one net on one routing
layer lie side by side, touching or overlapping across their width, with
different spans along it: their union would not be a rectangle (ASAP7
LEF58_RECTONLY; OpenROAD reports "Rect Only"). Wires are the ROUTED/NEW
path segments, each a rectangle of the layer's WIDTH extended by half a
width at both ends. Prints each pair; exit 1 if any.
"""
import re
import sys


def main():
    lef = re.sub(r'#[^\n]*', '', open(sys.argv[1], encoding='utf-8').read())
    dbu = int(re.search(r'DATABASE\s+MICRONS\s+(\d+)', lef).group(1)) if 'DATABASE' in lef else 1000
    width = {}
    for m in re.finditer(r'\nLAYER\s+(\S+)(.*?)\nEND\s+\1\b', lef, re.S):
        if re.search(r'\bTYPE\s+ROUTING\b', m.group(2)):
            w = re.search(r'\n\s*WIDTH\s+([\d.]+)\s*;', m.group(2))
            if w:
                width[m.group(1)] = round(float(w.group(1)) * dbu)
    d = open(sys.argv[2], encoding='utf-8').read()
    units = int(re.search(r'UNITS\s+DISTANCE\s+MICRONS\s+(\d+)', d).group(1))
    nets = d[d.index('\nNETS '):d.index('END NETS')]
    bad = 0
    for stmt in nets.split(';'):
        head = re.match(r'\s*-\s+(\S+)', stmt)
        if not head:
            continue
        rects = []
        for part in re.split(r'\+\s*ROUTED|\bNEW\b', stmt)[1:]:
            w = part.split()
            if not w or w[0] not in width:
                continue
            pts = [(int(x), int(y)) for x, y in re.findall(r'\(\s*(-?\d+)\s+(-?\d+)\s*(?:-?\d+\s*)?\)', part)]
            if len(pts) < 2:
                continue
            h = width[w[0]] * units // dbu // 2
            (x1, y1), (x2, y2) = pts[0], pts[1]
            rects.append((w[0], min(x1, x2) - h, min(y1, y2) - h, max(x1, x2) + h, max(y1, y2) + h))
        for i, a in enumerate(rects):
            for b in rects[i + 1:]:
                if a[0] != b[0] or a[3] < b[1] or b[3] < a[1] or a[4] < b[2] or b[4] < a[2]:
                    continue
                # Union is a rectangle when one contains the other or they
                # share both edges across the direction they join along.
                if (a[1] <= b[1] and a[2] <= b[2] and a[3] >= b[3] and a[4] >= b[4]) or \
                   (b[1] <= a[1] and b[2] <= a[2] and b[3] >= a[3] and b[4] >= a[4]) or \
                   (a[1] == b[1] and a[3] == b[3]) or (a[2] == b[2] and a[4] == b[4]):
                    continue
                # An L or T of a horizontal and a vertical wire (a turn) is
                # the router's normal shape; only parallel wires count.
                ha, hb = a[3] - a[1] >= a[4] - a[2], b[3] - b[1] >= b[4] - b[2]
                if ha != hb:
                    continue
                bad += 1
                print('%s: %s %s %s and %s' % (sys.argv[2], head.group(1), a[0], a[1:], b[1:]))
    print('%d side-by-side wire pairs' % bad)
    sys.exit(1 if bad else 0)


main()
