#!/usr/bin/env python3
# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
"""enclosure.py TECH.lef ROUTED.def: every via a routed DEF places, from its
VIAS section or from the technology LEF, encloses its cut on the metal below
and above by the cut layer's plain ENCLOSURE [BELOW | ABOVE] a b rules
(overhangs a and b on the two pairs of opposite sides, in either
orientation; any one rule suffices). Prints each violation; exit 1 if any.
"""
import re
import sys


def lef_rules(path):
    text = open(path, encoding='utf-8').read()
    text = re.sub(r'#[^\n]*', '', text)
    dbu = 1000
    m = re.search(r'DATABASE\s+MICRONS\s+(\d+)', text)
    if m:
        dbu = int(m.group(1))
    order, kinds, rules = [], {}, {}
    for m in re.finditer(r'\nLAYER\s+(\S+)(.*?)\nEND\s+\1\b', text, re.S):
        name, body = m.group(1), m.group(2)
        t = re.search(r'\bTYPE\s+(\w+)', body)
        kinds[name] = t.group(1) if t else ''
        order.append(name)
        for e in re.finditer(r'\bENCLOSURE\s+(?:(BELOW|ABOVE)\s+)?([\d.]+)\s+([\d.]+)\s*;', body):
            r = (round(float(e.group(2)) * dbu), round(float(e.group(3)) * dbu))
            for side in ([e.group(1)] if e.group(1) else ['BELOW', 'ABOVE']):
                rules.setdefault((name, side), []).append(r)
    vias = {}
    for m in re.finditer(r'\nVIA\s+(\S+)[^\n]*\n(.*?)\nEND\s+\1\b', text, re.S):
        vias[m.group(1)] = rects(m.group(2), dbu, True)
    return order, kinds, rules, vias, dbu


def rects(body, scale, lef):
    out, layer = [], None
    if lef:
        for line in body.split(';'):
            w = line.split()
            if len(w) >= 2 and w[0] == 'LAYER':
                layer = w[1]
            elif len(w) == 5 and w[0] == 'RECT' and layer:
                out.append((layer, *[round(float(v) * scale) for v in w[1:]]))
    else:
        for m in re.finditer(r'\+\s*RECT\s+(\S+)\s*\(\s*(-?\d+)\s+(-?\d+)\s*\)\s*\(\s*(-?\d+)\s+(-?\d+)\s*\)', body):
            out.append((m.group(1), *[int(v) for v in m.groups()[1:]]))
    return out


def main():
    order, kinds, rules, lefvias, dbu = lef_rules(sys.argv[1])
    d = open(sys.argv[2], encoding='utf-8').read()
    units = int(re.search(r'UNITS\s+DISTANCE\s+MICRONS\s+(\d+)', d).group(1))
    vias = {k: [(x[0], *[c * units // dbu for c in x[1:]]) for x in v] for k, v in lefvias.items()}
    m = re.search(r'\nVIAS\s+\d+\s*;(.*?)\nEND\s+VIAS', d, re.S)
    if m:
        for entry in m.group(1).split(';'):
            w = entry.split()
            if len(w) >= 2 and w[0] == '-':
                vias[w[1]] = rects(entry, 1, False)
    nets = d[d.index('\nNETS '):d.index('END NETS')] if '\nNETS ' in d else ''
    used = set()
    for stmt in nets.split(';'):
        for part in re.split(r'\+\s*ROUTED|\bNEW\b', stmt)[1:]:
            for tok in re.findall(r'\)\s*([A-Za-z_][\w\[\].]*)', part):
                if tok in vias:
                    used.add(tok)
    rule_scale = units / dbu
    bad = 0
    for name in sorted(used):
        shapes = vias[name]
        cuts = [s for s in shapes if kinds.get(s[0]) == 'CUT']
        for c in cuts:
            i = order.index(c[0])
            below = next((order[j] for j in range(i - 1, -1, -1) if kinds[order[j]] == 'ROUTING'), None)
            above = next((order[j] for j in range(i + 1, len(order)) if kinds[order[j]] == 'ROUTING'), None)
            for side, metal in (('BELOW', below), ('ABOVE', above)):
                plates = [s for s in shapes if s[0] == metal and s[1] <= c[1] and s[2] <= c[2] and s[3] >= c[3] and s[4] >= c[4]]
                rs = [(round(a * rule_scale), round(b * rule_scale)) for a, b in rules.get((c[0], side), [])] or [(0, 0)]
                ok = False
                for p in plates:
                    ox, oy = min(c[1] - p[1], p[3] - c[3]), min(c[2] - p[2], p[4] - c[4])
                    ok |= any((ox >= a and oy >= b) or (ox >= b and oy >= a) for a, b in rs)
                if not ok:
                    bad += 1
                    print('%s: %s cut %s not enclosed %s on %s (rules %s, plates %s)' %
                          (sys.argv[2], name, c[1:], side.lower(), metal, rs,
                           [s[1:] for s in shapes if s[0] == metal]))
    print('%d vias checked, %d enclosure violations' % (len(used), bad))
    sys.exit(1 if bad else 0)


main()
