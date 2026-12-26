#!/usr/bin/env python3
# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
"""Independent NDR spacing/width checker for routed DEFs.

usage: ndr_check.py LEF [LEF...] --def ROUTED.def[.gz] [--json out.json]
                    [--ndr-def OTHER.def] [--obs] [--max-print N]

For every net with `+ NONDEFAULTRULE <rule>`, every shape of that net on a
routing layer L (wire segments with DEF end extensions, RECT patches, metal
rectangles of its vias) must keep the rule's SPACING for L (DEF
NONDEFAULTRULES first, LEF NONDEFAULTRULE of that name as fallback) to every
shape of every other owner on L: regular wires, placed vias, component pin
shapes (LEF MACRO PIN PORT, transformed), IO pins, SPECIALNETS wires/vias
(and LEF OBS with --obs).  Distance = edge-to-edge Euclidean distance between
rectangles; 0 (touch or overlap) is a short, reported separately and on every
layer.  Layers where the rule has no SPACING get no spacing check.  Wire
segments of an NDR net drawn narrower than the rule WIDTH (TAPER) are width
violations.  Standard library only.  Always exits 0; the last line is
`NDR_VIOLATIONS=<n> NDR_NETS=<m>`.
"""
import argparse
import gzip
import json
import math
import os
import re
import sys
import time

# ----------------------------------------------------------------- geometry

def rect_dist(a, b):
    """Edge-to-edge Euclidean distance between rects (x1, y1, x2, y2).
    0 when they touch or overlap."""
    dx = b[0] - a[2]
    t = a[0] - b[2]
    if t > dx:
        dx = t
    dy = b[1] - a[3]
    t = a[1] - b[3]
    if t > dy:
        dy = t
    if dx <= 0:
        return dy if dy > 0 else 0.0
    if dy <= 0:
        return dx
    return math.hypot(dx, dy)


def gap_box(a, b):
    """Marker box between two rects (the gap region, or the overlap)."""
    if b[0] >= a[2]:
        x1, x2 = a[2], b[0]
    elif a[0] >= b[2]:
        x1, x2 = b[2], a[0]
    else:
        x1, x2 = max(a[0], b[0]), min(a[2], b[2])
    if b[1] >= a[3]:
        y1, y2 = a[3], b[1]
    elif a[1] >= b[3]:
        y1, y2 = b[3], a[1]
    else:
        y1, y2 = max(a[1], b[1]), min(a[3], b[3])
    return (x1, y1, x2, y2)


# Orientation about the origin (vias, IO pins).
def orient_pt(o, x, y):
    if o == 'N':
        return x, y
    if o == 'S':
        return -x, -y
    if o == 'W':
        return -y, x
    if o == 'E':
        return y, -x
    if o == 'FN':
        return -x, y
    if o == 'FS':
        return x, -y
    if o == 'FW':
        return y, x
    if o == 'FE':
        return -y, -x
    raise ValueError('bad orientation ' + o)


def orient_rect(o, r):
    ax, ay = orient_pt(o, r[0], r[1])
    bx, by = orient_pt(o, r[2], r[3])
    return (min(ax, bx), min(ay, by), max(ax, bx), max(ay, by))


# Component placement: macro of size (w, h) placed so that the oriented
# bounding box has its lower-left corner at (px, py).
def place_rect(o, w, h, px, py, r):
    x1, y1, x2, y2 = r
    if o == 'N':
        q = (x1, y1, x2, y2)
    elif o == 'S':
        q = (w - x2, h - y2, w - x1, h - y1)
    elif o == 'W':
        q = (h - y2, x1, h - y1, x2)
    elif o == 'E':
        q = (y1, w - x2, y2, w - x1)
    elif o == 'FN':
        q = (w - x2, y1, w - x1, y2)
    elif o == 'FS':
        q = (x1, h - y2, x2, h - y1)
    elif o == 'FW':
        q = (y1, x1, y2, x2)
    elif o == 'FE':
        q = (h - y2, w - x2, h - y1, w - x1)
    else:
        raise ValueError('bad orientation ' + o)
    return (q[0] + px, q[1] + py, q[2] + px, q[3] + py)


def poly_to_rects(pts):
    """Rectilinear polygon -> rectangles (horizontal slabs, even-odd)."""
    n = len(pts)
    if n < 3:
        return []
    ys = sorted(set(p[1] for p in pts))
    vedges = []
    for i in range(n):
        (xa, ya), (xb, yb) = pts[i], pts[(i + 1) % n]
        if xa == xb and ya != yb:
            vedges.append((xa, min(ya, yb), max(ya, yb)))
        elif xa != xb and ya != yb:
            # non-rectilinear polygon: fall back to bounding box
            xs = [p[0] for p in pts]
            return [(min(xs), ys[0], max(xs), ys[-1])]
    out = []
    for k in range(len(ys) - 1):
        y0, y1 = ys[k], ys[k + 1]
        ym = (y0 + y1) / 2.0
        xs = sorted(e[0] for e in vedges if e[1] < ym < e[2])
        for j in range(0, len(xs) - 1, 2):
            if xs[j] < xs[j + 1]:
                out.append((xs[j], y0, xs[j + 1], y1))
    return out


# ----------------------------------------------------------------- LEF

LEF_TOK = re.compile(r'"[^"]*"|[^\s;]+|;')


class Tech:
    def __init__(self):
        self.lef_dbu = None
        self.layers = {}       # name -> dict(type, width, spacing, wireext)
        self.layer_order = []
        self.vias = {}         # name -> [(layer, rect_um)]
        self.lef_ndrs = {}     # name -> {layer: dict(width, spacing, wireext)}
        self.macros = {}       # name -> dict(size, origin, pins{name:[(l, r)]}, obs[])


def lef_tokens(path):
    with open(path, encoding='utf-8', errors='replace') as f:
        text = f.read()
    text = re.sub(r'#[^\n]*', '', text)
    return LEF_TOK.findall(text)


def skip_to_semi(t, i):
    while t[i] != ';':
        i += 1
    return i + 1


def skip_block(t, i, name):
    """i is just after the block header; skip to after 'END name'."""
    n = len(t)
    while i < n - 1:
        if t[i] == 'END' and t[i + 1] == name:
            return i + 2
        i += 1
    return n


def parse_lef_geom(t, i, end_names):
    """Parse LAYER/RECT/POLYGON statements until a token in end_names
    (at statement start).  Returns (list of (layer, rect_um), i)."""
    shapes = []
    layer = None
    while i < len(t) and t[i] not in end_names:
        k = t[i]
        if k == 'LAYER':
            layer = t[i + 1]
            i = skip_to_semi(t, i)
        elif k == 'RECT':
            j = i + 1
            if t[j] == 'MASK':
                j += 2
            v = [float(x) for x in t[j:j + 4]]
            shapes.append((layer, (min(v[0], v[2]), min(v[1], v[3]),
                                   max(v[0], v[2]), max(v[1], v[3]))))
            i = skip_to_semi(t, i)
        elif k == 'POLYGON':
            j = i + 1
            if t[j] == 'MASK':
                j += 2
            e = j
            while t[e] != ';':
                e += 1
            v = [float(x) for x in t[j:e]]
            pts = [(v[m], v[m + 1]) for m in range(0, len(v) - 1, 2)]
            for r in poly_to_rects(pts):
                shapes.append((layer, r))
            i = e + 1
        else:
            i = skip_to_semi(t, i)
    return shapes, i


def parse_lef(path, tech):
    t = lef_tokens(path)
    n = len(t)
    i = 0
    while i < n:
        k = t[i]
        if k == 'UNITS':
            j = i + 1
            while not (t[j] == 'END' and t[j + 1] == 'UNITS'):
                if t[j] == 'DATABASE' and t[j + 1] == 'MICRONS':
                    tech.lef_dbu = int(float(t[j + 2]))
                j += 1
            i = j + 2
        elif k == 'LAYER':
            name = t[i + 1]
            j = i + 2
            d = {'type': None, 'width': None, 'spacing': None, 'wireext': None}
            while j < n and not (t[j] == 'END' and t[j + 1] == name):
                if t[j] == 'TYPE' and d['type'] is None:
                    d['type'] = t[j + 1]
                elif t[j] == 'WIDTH' and d['width'] is None and t[j - 1] == ';':
                    d['width'] = float(t[j + 1])
                elif t[j] == 'SPACING' and t[j - 1] == ';' and d['spacing'] is None:
                    try:
                        d['spacing'] = float(t[j + 1])
                    except ValueError:
                        pass
                elif t[j] == 'WIREEXTENSION' and t[j - 1] == ';':
                    d['wireext'] = float(t[j + 1])
                if t[j].startswith('"'):
                    pass
                j += 1
            if name not in tech.layers:
                tech.layer_order.append(name)
            tech.layers[name] = d
            i = j + 2
        elif k == 'VIA':
            name = t[i + 1]
            i += 2
            if i < n and t[i].upper() in ('DEFAULT', 'GENERATED'):
                i += 1
            if i < n and t[i] == ';':
                i += 1
            body_start = i
            e = skip_block(t, i, name)
            body = t[body_start:e - 2]
            tech.vias[name] = parse_lef_via_body(body)
            i = e
        elif k == 'VIARULE' or k == 'SITE':
            name = t[i + 1]
            i = skip_block(t, i + 2, name)
        elif k == 'SPACING':
            i = skip_block(t, i + 1, 'SPACING')
        elif k == 'BEGINEXT':
            while i < n and t[i] != 'ENDEXT':
                i += 1
            i += 1
        elif k == 'NONDEFAULTRULE':
            name = t[i + 1]
            i += 2
            rule = {}
            while i < n and not (t[i] == 'END' and t[i + 1] == name):
                if t[i] == 'LAYER':
                    ln = t[i + 1]
                    j = i + 2
                    d = {'width': None, 'spacing': None, 'wireext': None}
                    while not (t[j] == 'END' and t[j + 1] == ln):
                        if t[j] == 'WIDTH':
                            d['width'] = float(t[j + 1])
                        elif t[j] == 'SPACING':
                            d['spacing'] = float(t[j + 1])
                        elif t[j] == 'WIREEXTENSION':
                            d['wireext'] = float(t[j + 1])
                        j += 1
                    rule[ln] = d
                    i = j + 2
                elif t[i] in ('VIA', 'VIARULE'):
                    vn = t[i + 1]
                    i = skip_block(t, i + 2, vn)
                elif t[i] == 'SPACING':
                    i = skip_block(t, i + 1, 'SPACING')
                elif t[i] == 'PROPERTY' or t[i] == 'USEVIA' or t[i] == 'USEVIARULE' \
                        or t[i] == 'MINCUTS' or t[i] == 'HARDSPACING':
                    i = skip_to_semi(t, i)
                else:
                    i += 1
            tech.lef_ndrs[name] = rule
            i += 2
        elif k == 'MACRO':
            name = t[i + 1]
            i += 2
            m = {'size': (0.0, 0.0), 'origin': (0.0, 0.0), 'pins': {}, 'obs': []}
            while i < n and not (t[i] == 'END' and t[i + 1] == name):
                if t[i] == 'SIZE':
                    m['size'] = (float(t[i + 1]), float(t[i + 3]))
                    i = skip_to_semi(t, i)
                elif t[i] == 'ORIGIN':
                    m['origin'] = (float(t[i + 1]), float(t[i + 2]))
                    i = skip_to_semi(t, i)
                elif t[i] == 'PIN':
                    pn = t[i + 1]
                    i += 2
                    shapes = []
                    while not (t[i] == 'END' and t[i + 1] == pn):
                        if t[i] == 'PORT':
                            s, i = parse_lef_geom(t, i + 1, ('END',))
                            shapes.extend(s)
                            i += 1  # END of PORT
                        else:
                            i = skip_to_semi(t, i)
                    m['pins'].setdefault(pn, []).extend(shapes)
                    i += 2
                elif t[i] == 'OBS':
                    s, i = parse_lef_geom(t, i + 1, ('END',))
                    m['obs'].extend(s)
                    i += 1
                elif t[i] in ('FOREIGN', 'CLASS', 'SYMMETRY', 'SITE', 'SOURCE',
                              'EEQ', 'PROPERTY', 'FIXEDMASK'):
                    i = skip_to_semi(t, i)
                elif t[i] == 'DENSITY':
                    i = skip_block(t, i + 1, 'DENSITY')
                else:
                    i += 1
            tech.macros[name] = m
            i += 2
        elif k == 'PROPERTYDEFINITIONS':
            i = skip_block(t, i + 1, 'PROPERTYDEFINITIONS')
        elif k == 'END' and i + 1 < n and t[i + 1] == 'LIBRARY':
            break
        else:
            i += 1


def parse_lef_via_body(body):
    """LEF VIA body (after header ';'), fixed geometry or VIARULE params."""
    if 'VIARULE' in body and 'CUTSIZE' in body:
        params = {}
        i = 0
        while i < len(body):
            k = body[i]
            j = i + 1
            vals = []
            while j < len(body) and body[j] != ';':
                vals.append(body[j])
                j += 1
            params[k] = vals
            i = j + 1
        return viarule_shapes(params, 1.0)
    shapes, _ = parse_lef_geom(body + ['END'], 0, ('END',))
    return shapes


def viarule_shapes(p, scale):
    """Metal (and cut-layer bbox) rects of a parametrized via.
    p: keyword -> list of string values (CUTSIZE, LAYERS, CUTSPACING,
    ENCLOSURE, ROWCOL, ORIGIN, OFFSET)."""
    f = lambda v: float(v) * scale
    cw, ch = f(p['CUTSIZE'][0]), f(p['CUTSIZE'][1])
    bot, cut, top = p['LAYERS'][:3]
    csx, csy = f(p['CUTSPACING'][0]), f(p['CUTSPACING'][1])
    enc = [f(v) for v in p['ENCLOSURE'][:4]]
    rows, cols = 1, 1
    if 'ROWCOL' in p:
        rows, cols = int(p['ROWCOL'][0]), int(p['ROWCOL'][1])
    ox, oy = 0.0, 0.0
    if 'ORIGIN' in p:
        ox, oy = f(p['ORIGIN'][0]), f(p['ORIGIN'][1])
    off = [0.0, 0.0, 0.0, 0.0]
    if 'OFFSET' in p:
        off = [f(v) for v in p['OFFSET'][:4]]
    aw = cols * cw + (cols - 1) * csx
    ah = rows * ch + (rows - 1) * csy
    bx, by = ox + off[0], oy + off[1]
    tx, ty = ox + off[2], oy + off[3]
    return [
        (bot, (bx - aw / 2 - enc[0], by - ah / 2 - enc[1],
               bx + aw / 2 + enc[0], by + ah / 2 + enc[1])),
        (cut, (ox - aw / 2, oy - ah / 2, ox + aw / 2, oy + ah / 2)),
        (top, (tx - aw / 2 - enc[2], ty - ah / 2 - enc[3],
               tx + aw / 2 + enc[2], ty + ah / 2 + enc[3])),
    ]


# ----------------------------------------------------------------- DEF reader

def open_text(path):
    if path.endswith('.gz'):
        return gzip.open(path, 'rt', encoding='utf-8', errors='replace')
    return open(path, encoding='utf-8', errors='replace')


SECTIONS = ('VIAS', 'NONDEFAULTRULES', 'COMPONENTS', 'PINS', 'SPECIALNETS', 'NETS')


def read_def_sections(path):
    """Return (dbu, {section: list of statement strings}).  Statements are
    split on ';' (DEF statements inside these sections end with ';')."""
    dbu = None
    sec = {}
    cur = None
    buf = []
    with open_text(path) as f:
        for line in f:
            s = line.strip()
            if cur is None:
                if s.startswith('UNITS DISTANCE MICRONS'):
                    dbu = int(s.split()[3])
                    continue
                w = s.split(None, 1)
                if w and w[0] in SECTIONS and len(w) > 1:
                    cur = w[0]
                    buf = []
                continue
            if s.startswith('END ' + cur) or s == 'END ' + cur:
                text = ''.join(buf)
                sec[cur] = text
                cur = None
                continue
            if s.startswith('#'):
                continue
            buf.append(line)
    out = {}
    for k, text in sec.items():
        out[k] = [x for x in text.split(';')]
    return dbu, out


def tok(stmt):
    if '(' in stmt or ')' in stmt:
        stmt = stmt.replace('(', ' ( ').replace(')', ' ) ')
    return stmt.split()


# ----------------------------------------------------------------- checker

class Checker:
    def __init__(self, tech, dbu, args):
        self.tech = tech
        self.dbu = dbu
        self.args = args
        self.routing = set(l for l, d in tech.layers.items() if d['type'] == 'ROUTING')
        self.vias = {}          # name -> [(layer, rect_dbu)]
        for vn, shapes in tech.vias.items():
            self.vias[vn] = [(l, tuple(round(v * dbu, 3) for v in r)) for l, r in shapes]
        self.via_layers = {}
        self.def_ndrs = {}
        self.ndr_of = {}        # net -> rule name
        self.rules = {}         # rule -> {layer: (width, spacing|None, wireext|None)}
        self.violations = {}    # key -> list of markers
        self.nshapes_checked = 0
        self.width_viol = []
        self.unknown = set()
        self.inst = 0
        self.ntaper = 0
        self.own_pins = {}      # (ndr net, layer) -> [rect] of its own pin shapes

    # ---- units
    def um(self, v):
        return v * self.dbu

    def default_width(self, layer):
        w = self.tech.layers.get(layer, {}).get('width')
        return round(w * self.dbu) if w is not None else 0

    def default_ext(self, layer, width):
        e = self.tech.layers.get(layer, {}).get('wireext')
        if e is not None:
            return round(e * self.dbu)
        return width / 2.0

    # ---- DEF VIAS
    def parse_def_vias(self, stmts):
        for st in stmts:
            t = tok(st)
            if not t or t[0] != '-':
                continue
            name = t[1]
            i = 2
            shapes = []
            params = {}
            while i < len(t):
                if t[i] == '+':
                    k = t[i + 1]
                    j = i + 2
                    if k == 'RECT':
                        layer = t[j]
                        j += 1
                        if t[j] == '+' and t[j + 1] == 'MASK':
                            j += 3
                        v = [float(t[j + 1]), float(t[j + 2]), float(t[j + 5]), float(t[j + 6])]
                        shapes.append((layer, (min(v[0], v[2]), min(v[1], v[3]),
                                               max(v[0], v[2]), max(v[1], v[3]))))
                        i = j + 8
                        continue
                    if k == 'POLYGON':
                        layer = t[j]
                        j += 1
                        if t[j] == '+' and t[j + 1] == 'MASK':
                            j += 3
                        pts = []
                        while j < len(t) and t[j] == '(':
                            pts.append((float(t[j + 1]), float(t[j + 2])))
                            j += 4
                        for r in poly_to_rects(pts):
                            shapes.append((layer, r))
                        i = j
                        continue
                    vals = []
                    while j < len(t) and t[j] != '+':
                        vals.append(t[j])
                        j += 1
                    params[k] = vals
                    i = j
                else:
                    i += 1
            if 'VIARULE' in params and 'CUTSIZE' in params:
                shapes = viarule_shapes(params, 1.0)
            self.vias[name] = shapes

    def via_pair(self, vn):
        r = self.via_layers.get(vn)
        if r is None:
            ls = []
            for l, _ in self.vias.get(vn, ()):
                if l in self.routing and l not in ls:
                    ls.append(l)
            ls.sort(key=lambda l: self.tech.layer_order.index(l)
                    if l in self.tech.layer_order else 0)
            r = tuple(ls)
            self.via_layers[vn] = r
        return r

    # ---- NDR rules
    def parse_def_ndrs(self, stmts):
        for st in stmts:
            t = tok(st)
            if not t or t[0] != '-':
                continue
            name = t[1]
            rule = {}
            i = 2
            while i < len(t):
                if t[i] == '+' and t[i + 1] == 'LAYER':
                    ln = t[i + 2]
                    j = i + 3
                    d = {'width': None, 'spacing': None, 'wireext': None}
                    while j < len(t) and t[j] != '+':
                        if t[j] == 'WIDTH':
                            d['width'] = int(float(t[j + 1]))
                        elif t[j] == 'SPACING':
                            d['spacing'] = int(float(t[j + 1]))
                        elif t[j] == 'WIREEXT':
                            d['wireext'] = int(float(t[j + 1]))
                        j += 1
                    rule[ln] = d
                    i = j
                else:
                    i += 1
            self.def_ndrs[name] = rule

    def rule(self, name):
        r = self.rules.get(name)
        if r is not None:
            return r
        r = {}
        if name in self.def_ndrs:
            for l, d in self.def_ndrs[name].items():
                r[l] = (d['width'], d['spacing'], d['wireext'])
        elif name in self.tech.lef_ndrs:
            for l, d in self.tech.lef_ndrs[name].items():
                f = lambda v: None if v is None else round(v * self.dbu)
                r[l] = (f(d['width']), f(d['spacing']), f(d['wireext']))
        else:
            print('WARNING: NONDEFAULTRULE %s not found in DEF or LEF' % name)
        self.rules[name] = r
        return r

    # ---- routing path parser (regular and special wiring)
    def path_shapes(self, t, i, special, width_of, emit):
        """t[i] is the layer name after ROUTED/FIXED/COVER/NOSHIELD/NEW.
        Calls emit(layer, rect, kind, width_info).  Returns index of the
        '+' or end that terminates the wiring."""
        n = len(t)
        vias = self.vias
        while i < n:
            layer = t[i]
            i += 1
            taper = False
            width = None
            if special:
                width = float(t[i])
                i += 1
            prev = None  # (x, y, ext)
            while i < n:
                k = t[i]
                if k == '(':
                    x = t[i + 1]
                    y = t[i + 2]
                    if t[i + 3] != ')':
                        ext = float(t[i + 3])
                        i += 5
                    else:
                        ext = None
                        i += 4
                    if prev is not None:
                        x = prev[0] if x == '*' else float(x)
                        y = prev[1] if y == '*' else float(y)
                    else:
                        x = float(x)
                        y = float(y)
                    if width is None:
                        width = width_of(layer, taper)
                    cur = (x, y, ext)
                    if prev is not None and (prev[0] != x or prev[1] != y):
                        hw = width / 2.0
                        if special:
                            e0 = hw if prev[2] is None else prev[2]
                            e1 = hw if ext is None else ext
                        else:
                            de = self.ext_of(layer, width)
                            e0 = de if prev[2] is None else prev[2]
                            e1 = de if ext is None else ext
                        px, py = prev[0], prev[1]
                        if py == y:
                            if px < x:
                                r = (px - e0, y - hw, x + e1, y + hw)
                            else:
                                r = (x - e1, y - hw, px + e0, y + hw)
                        elif px == x:
                            if py < y:
                                r = (x - hw, py - e0, x + hw, y + e1)
                            else:
                                r = (x - hw, y - e1, x + hw, py + e0)
                        else:  # diagonal: bounding box (approximation)
                            r = (min(px, x) - hw, min(py, y) - hw,
                                 max(px, x) + hw, max(py, y) + hw)
                        emit(layer, r, 'wire', (width, taper))
                    prev = cur
                elif k == 'NEW':
                    i += 1
                    break
                elif k == '+':
                    if special and i + 1 < n and t[i + 1] in ('SHAPE', 'STYLE', 'MASK'):
                        i += 3
                        continue
                    return i
                elif k == 'MASK':
                    i += 2
                elif k == 'TAPER':
                    taper = True
                    width = None
                    i += 1
                elif k == 'TAPERRULE':
                    taper = True
                    width = None
                    i += 2
                elif k == 'STYLE':
                    i += 2
                elif k == 'RECT':
                    if prev is not None:
                        dx1, dy1, dx2, dy2 = (float(v) for v in t[i + 2:i + 6])
                        emit(layer, (prev[0] + min(dx1, dx2), prev[1] + min(dy1, dy2),
                                     prev[0] + max(dx1, dx2), prev[1] + max(dy1, dy2)),
                             'patch', None)
                    i += 7
                elif k == 'VIRTUAL':
                    x, y = t[i + 2], t[i + 3]
                    x = prev[0] if x == '*' else float(x)
                    y = prev[1] if y == '*' else float(y)
                    prev = (x, y, None)
                    i += 5
                elif k in vias:
                    i += 1
                    o = 'N'
                    if i < n and t[i] in ('N', 'S', 'E', 'W', 'FN', 'FS', 'FE', 'FW'):
                        o = t[i]
                        i += 1
                    nx, ny, sx, sy = 1, 1, 0.0, 0.0
                    if i < n and t[i] == 'DO':
                        nx, ny = int(t[i + 1]), int(t[i + 3])
                        sx, sy = float(t[i + 5]), float(t[i + 6])
                        i += 7
                    if prev is not None:
                        for ix in range(nx):
                            for iy in range(ny):
                                cx = prev[0] + ix * sx
                                cy = prev[1] + iy * sy
                                self.inst += 1
                                for vl, vr in vias[k]:
                                    if vl in self.routing:
                                        q = vr if o == 'N' else orient_rect(o, vr)
                                        emit(vl, (q[0] + cx, q[1] + cy, q[2] + cx, q[3] + cy),
                                             'via', self.inst)
                    pr = self.via_pair(k)
                    if len(pr) == 2:
                        if layer == pr[0]:
                            layer = pr[1]
                        elif layer == pr[1]:
                            layer = pr[0]
                        width = None if not special else width
                        if not special:
                            taper = False
                else:
                    if k not in self.unknown:
                        self.unknown.add(k)
                        print('WARNING: unknown token in wiring (via not defined?): %r' % k)
                    i += 1
            else:
                return i
        return i

    def ext_of(self, layer, width):
        return self.default_ext(layer, width)

    # ---- NDR net collection
    def collect_ndr(self, net_stmts, ndr_override):
        """First pass over NETS: NDR nets' shapes, connections of all nets."""
        self.pin_net = {}
        ndr_shapes = []   # (layer, rect, owner, kind, req)
        nets_with_ndr = 0
        for st in net_stmts:
            s = st.lstrip()
            if not s.startswith('-'):
                continue
            # connections (cheap: up to first '+')
            p = s.find('+')
            head = s if p < 0 else s[:p]
            ht = tok(head)
            name = ht[1]
            j = 2
            while j + 3 < len(ht) and ht[j] == '(':
                if ht[j + 1] != 'PIN' and ht[j + 1] != '*':
                    self.pin_net[(ht[j + 1], ht[j + 2])] = name
                j += 4
                while j < len(ht) and ht[j] != '(':
                    j += 1  # + SYNTHESIZED etc. never here, but be safe
            rname = None
            if ndr_override is not None:
                rname = ndr_override.get(name)
            elif 'NONDEFAULTRULE' in s:
                t = tok(s)
                for q in range(len(t) - 2):
                    if t[q] == '+' and t[q + 1] == 'NONDEFAULTRULE':
                        rname = t[q + 2]
                        break
            if rname is None:
                continue
            nets_with_ndr += 1
            self.ndr_of[name] = rname
            rule = self.rule(rname)
            self.ndr_net_shapes(name, rule, tok(s), ndr_shapes)
        return ndr_shapes, nets_with_ndr

    def ndr_net_shapes(self, name, rule, t, out):
        def width_of(layer, taper):
            if not taper:
                d = rule.get(layer)
                if d is not None and d[0] is not None:
                    return d[0]
            return self.default_width(layer)

        strict = self.args.taper_strict

        def emit(layer, r, kind, info):
            d = rule.get(layer)
            req = d[1] if d is not None else None
            inst = -1
            if kind == 'wire':
                w, taper = info
                if taper:
                    self.ntaper += 1
                    if not strict:
                        # DEF TAPER: this segment uses the default rule, so only
                        # shorts are checked for it
                        out.append((layer, r, name, 'taper-wire', None, -1))
                        return
                if d is not None and d[0] is not None and w < d[0]:
                    self.width_viol.append((name, layer, d[0], w, r))
            elif kind == 'via':
                inst = info
            out.append((layer, r, name, kind, req, inst))

        saved = self.ext_of

        def ext_of(layer, width):
            d = rule.get(layer)
            if d is not None and d[2] is not None:
                return d[2]
            return saved(layer, width)
        self.ext_of = ext_of
        try:
            self.walk_net(t, False, width_of, emit)
        finally:
            self.ext_of = saved

    def walk_net(self, t, special, width_of, emit):
        i = 2
        n = len(t)
        while i < n:
            if t[i] == '+' and i + 1 < n:
                k = t[i + 1]
                if k in ('ROUTED', 'FIXED', 'COVER', 'NOSHIELD'):
                    i = self.path_shapes(t, i + 2, special, width_of, emit)
                    continue
                if special and k == 'RECT':
                    layer = t[i + 2]
                    j = i + 3
                    if t[j] == '+' and t[j + 1] == 'MASK':
                        j += 3
                    v = [float(t[j + 1]), float(t[j + 2]), float(t[j + 5]), float(t[j + 6])]
                    emit(layer, (min(v[0], v[2]), min(v[1], v[3]),
                                 max(v[0], v[2]), max(v[1], v[3])), 'rect', None)
                    i = j + 8
                    continue
                if special and k == 'POLYGON':
                    layer = t[i + 2]
                    j = i + 3
                    if t[j] == '+' and t[j + 1] == 'MASK':
                        j += 3
                    pts = []
                    while j < n and t[j] == '(':
                        pts.append((float(t[j + 1]), float(t[j + 2])))
                        j += 4
                    for r in poly_to_rects(pts):
                        emit(layer, r, 'rect', None)
                    i = j
                    continue
                if special and k == 'VIA':
                    vn = t[i + 2]
                    j = i + 3
                    o = 'N'
                    if t[j] in ('N', 'S', 'E', 'W', 'FN', 'FS', 'FE', 'FW'):
                        o = t[j]
                        j += 1
                    while j < n and t[j] == '(':
                        cx, cy = float(t[j + 1]), float(t[j + 2])
                        self.inst += 1
                        for vl, vr in self.vias.get(vn, ()):
                            if vl in self.routing:
                                q = orient_rect(o, vr)
                                emit(vl, (q[0] + cx, q[1] + cy, q[2] + cx, q[3] + cy),
                                     'via', self.inst)
                        j += 4
                    i = j
                    continue
                i += 2
            else:
                i += 1

    # ---- spatial index of NDR shapes
    def build_index(self, ndr_shapes):
        self.ndr_shapes = ndr_shapes
        self.maxreq = {}
        for l, r, o, k, req, inst in ndr_shapes:
            if req is not None and req > self.maxreq.get(l, 0):
                self.maxreq[l] = req
        self.bin = {}
        self.grid = {}
        mpitch = 0
        for l in set(s[0] for s in ndr_shapes):
            s = self.maxreq.get(l, 0)
            self.bin[l] = max(8 * s, 2 * self.dbu)  # >= 2 um
            self.grid[l] = {}
        for idx, (l, r, o, k, req, inst) in enumerate(ndr_shapes):
            b = self.bin[l]
            g = self.grid[l]
            for bx in range(int(r[0] // b), int(r[2] // b) + 1):
                for by in range(int(r[1] // b), int(r[3] // b) + 1):
                    g.setdefault((bx, by), []).append(idx)
        # coarse occupancy for quick rejection of components
        self.coarse = 20 * self.dbu
        self.coarse_set = set()
        cs = self.coarse
        for l, r, o, k, req, inst in ndr_shapes:
            m = self.maxreq.get(l, 0)
            for bx in range(int((r[0] - m) // cs), int((r[2] + m) // cs) + 1):
                for by in range(int((r[1] - m) // cs), int((r[3] + m) // cs) + 1):
                    self.coarse_set.add((bx, by))

    def near_coarse(self, x1, y1, x2, y2):
        cs = self.coarse
        cset = self.coarse_set
        for bx in range(int(x1 // cs), int(x2 // cs) + 1):
            for by in range(int(y1 // cs), int(y2 // cs) + 1):
                if (bx, by) in cset:
                    return True
        return False

    def query(self, layer, r, owner, okind, other_ndr_req=None):
        """Check one foreign shape against the NDR shapes on its layer."""
        g = self.grid.get(layer)
        if g is None:
            return
        self.nshapes_checked += 1
        s = self.maxreq.get(layer, 0)
        if other_ndr_req is not None and other_ndr_req > s:
            s = other_ndr_req
        b = self.bin[layer]
        bx1 = int((r[0] - s) // b)
        bx2 = int((r[2] + s) // b)
        by1 = int((r[1] - s) // b)
        by2 = int((r[3] + s) // b)
        cand = None
        if bx1 == bx2 and by1 == by2:
            cand = g.get((bx1, by1))
            if not cand:
                return
        else:
            cs = set()
            for bx in range(bx1, bx2 + 1):
                for by in range(by1, by2 + 1):
                    v = g.get((bx, by))
                    if v:
                        cs.update(v)
            if not cs:
                return
            cand = cs
        shapes = self.ndr_shapes
        for idx in cand:
            l, nr, no, nk, req, inst = shapes[idx]
            if no == owner:
                continue
            if other_ndr_req is not None:
                # NDR wire/via vs NDR wire/via: each pair once, rule = max
                if not (no < owner):
                    continue
                oreq = other_ndr_req
                if oreq is not None and (req is None or oreq > req):
                    req = oreq
            d = rect_dist(nr, r)
            if d <= 0:
                kind = 'short'
            elif req is not None and d < req:
                kind = 'spacing'
            else:
                continue
            key = (kind, no, owner, layer)
            self.violations.setdefault(key, []).append(
                (gap_box(nr, r), d, req if req is not None else 0, nk, okind, idx))

    # ---- foreign shape streams
    def check_components(self, stmts):
        tech = self.tech
        dbu = self.dbu
        cache = {}
        use_obs = self.args.obs
        for st in stmts:
            t = tok(st)
            if len(t) < 3 or t[0] != '-':
                continue
            comp, macro = t[1], t[2]
            pos = None
            for q in range(3, len(t) - 6):
                if t[q] == '+' and t[q + 1] in ('PLACED', 'FIXED', 'COVER'):
                    pos = (float(t[q + 3]), float(t[q + 4]), t[q + 6])
                    break
            if pos is None:
                continue
            m = tech.macros.get(macro)
            if m is None:
                continue
            c = cache.get(macro)
            if c is None:
                w, h = round(m['size'][0] * dbu), round(m['size'][1] * dbu)
                ox, oy = m['origin']
                lst = []
                for pn, shapes in m['pins'].items():
                    for l, r in shapes:
                        if l in self.grid:
                            lst.append((pn, l, (round((r[0] + ox) * dbu), round((r[1] + oy) * dbu),
                                                round((r[2] + ox) * dbu), round((r[3] + oy) * dbu))))
                if use_obs:
                    for l, r in m['obs']:
                        if l in self.grid:
                            lst.append((None, l, (round((r[0] + ox) * dbu), round((r[1] + oy) * dbu),
                                                  round((r[2] + ox) * dbu), round((r[3] + oy) * dbu))))
                c = (w, h, lst)
                cache[macro] = c
            w, h, lst = c
            if not lst:
                continue
            px, py, o = pos
            ww, hh = (h, w) if o in ('E', 'W', 'FE', 'FW') else (w, h)
            if not self.near_coarse(px, py, px + ww, py + hh):
                continue
            for pn, l, r in lst:
                q = place_rect(o, w, h, px, py, r)
                if pn is None:
                    self.query(l, q, 'OBS:' + comp, 'obs')
                else:
                    owner = self.pin_net.get((comp, pn), comp + '/' + pn)
                    if owner in self.ndr_of:
                        self.own_pins.setdefault((owner, l), []).append(q)
                    self.query(l, q, owner, 'pin')

    def check_iopins(self, stmts):
        for st in stmts:
            t = tok(st)
            if len(t) < 2 or t[0] != '-':
                continue
            pname = t[1]
            net = pname
            ports = []
            cur = {'shapes': [], 'pos': None}
            i = 2
            n = len(t)
            while i < n:
                if t[i] == '+' and i + 1 < n:
                    k = t[i + 1]
                    if k == 'NET':
                        net = t[i + 2]
                        i += 3
                    elif k == 'PORT':
                        if cur['shapes'] or cur['pos']:
                            ports.append(cur)
                        cur = {'shapes': [], 'pos': None}
                        i += 2
                    elif k == 'LAYER':
                        l = t[i + 2]
                        j = i + 3
                        while t[j] != '(':
                            j += 1
                        v = [float(t[j + 1]), float(t[j + 2]), float(t[j + 5]), float(t[j + 6])]
                        cur['shapes'].append((l, (min(v[0], v[2]), min(v[1], v[3]),
                                                  max(v[0], v[2]), max(v[1], v[3]))))
                        i = j + 8
                    elif k == 'POLYGON':
                        l = t[i + 2]
                        j = i + 3
                        while t[j] != '(':
                            j += 1
                        pts = []
                        while j < n and t[j] == '(':
                            pts.append((float(t[j + 1]), float(t[j + 2])))
                            j += 4
                        for r in poly_to_rects(pts):
                            cur['shapes'].append((l, r))
                        i = j
                    elif k == 'VIA':
                        vn = t[i + 2]
                        j = i + 3
                        cx, cy = float(t[j + 1]), float(t[j + 2])
                        for vl, vr in self.vias.get(vn, ()):
                            cur['shapes'].append((vl, (vr[0] + cx, vr[1] + cy,
                                                       vr[2] + cx, vr[3] + cy)))
                        i = j + 4
                    elif k in ('PLACED', 'FIXED', 'COVER'):
                        cur['pos'] = (float(t[i + 3]), float(t[i + 4]), t[i + 6])
                        i += 7
                    else:
                        i += 2
                else:
                    i += 1
            ports.append(cur)
            for p in ports:
                if p['pos'] is None:
                    continue
                px, py, o = p['pos']
                for l, r in p['shapes']:
                    if l not in self.grid:
                        continue
                    q = orient_rect(o, r)
                    q = (q[0] + px, q[1] + py, q[2] + px, q[3] + py)
                    if net in self.ndr_of:
                        self.own_pins.setdefault((net, l), []).append(q)
                    self.query(l, q, net, 'iopin')

    def check_specialnets(self, stmts):
        for st in stmts:
            s = st.lstrip()
            if not s.startswith('-'):
                continue
            t = tok(s)
            owner = t[1]

            def emit(layer, r, kind, info, owner=owner):
                if layer in self.grid:
                    self.query(layer, r, owner, 'special-' + kind)
            self.walk_net(t, True, None, emit)

    def check_nets(self, stmts):
        dw = {}

        def width_of(layer, taper):
            w = dw.get(layer)
            if w is None:
                w = self.default_width(layer)
                dw[layer] = w
            return w
        ndr_of = self.ndr_of
        for st in stmts:
            s = st.lstrip()
            if not s.startswith('-'):
                continue
            if 'ROUTED' not in s and 'FIXED' not in s and 'COVER' not in s \
                    and 'NOSHIELD' not in s:
                continue
            t = tok(s)
            owner = t[1]
            if owner in ndr_of:
                continue  # NDR-NDR pairs handled from the NDR shape list

            def emit(layer, r, kind, info, owner=owner):
                if layer in self.grid:
                    self.query(layer, r, owner, kind)
            self.walk_net(t, False, width_of, emit)

    def check_ndr_pairs(self):
        for l, r, o, k, req, inst in self.ndr_shapes:
            self.query(l, r, o, 'ndr-' + k, other_ndr_req=req if req is not None else 0)

    def mark_access(self):
        """An NDR shape is a pin-access shape when it touches one of its own
        net's pin shapes on its layer, or belongs to a via instance that does."""
        own = self.own_pins
        touch = []
        inst_acc = set()
        for l, r, o, k, req, inst in self.ndr_shapes:
            a = False
            for p in own.get((o, l), ()):
                if rect_dist(r, p) <= 0:
                    a = True
                    break
            touch.append(a)
            if a and inst >= 0:
                inst_acc.add(inst)
        self.access = [touch[i] or (s[5] >= 0 and s[5] in inst_acc)
                       for i, s in enumerate(self.ndr_shapes)]

    # ---- clustering
    def clusters(self):
        out = []
        for key, marks in self.violations.items():
            kind, net, other, layer = key
            marks.sort(key=lambda m: m[0][0])
            n = len(marks)
            parent = list(range(n))

            def find(a):
                while parent[a] != a:
                    parent[a] = parent[parent[a]]
                    a = parent[a]
                return a
            for a in range(n):
                ba = marks[a][0]
                g = marks[a][2]
                for b in range(a + 1, n):
                    bb = marks[b][0]
                    if bb[0] > ba[2] + g:
                        break
                    if bb[1] <= ba[3] + g and ba[1] <= bb[3] + g and bb[0] <= ba[2] + g:
                        ra, rb = find(a), find(b)
                        if ra != rb:
                            parent[ra] = rb
            groups = {}
            for a in range(n):
                groups.setdefault(find(a), []).append(marks[a])
            for ms in groups.values():
                worst = min(ms, key=lambda m: m[1])
                box, d, req, nk, ok, idx = worst
                acc = all(self.access[m[5]] for m in ms)
                out.append({
                    'access': acc,
                    'type': kind, 'net': net, 'rule': self.ndr_of.get(net),
                    'other': other, 'other_kind': ok, 'ndr_shape': nk,
                    'layer': layer, 'required_um': req / self.dbu,
                    'actual_um': round(d / self.dbu, 6),
                    'x_um': round((box[0] + box[2]) / 2 / self.dbu, 4),
                    'y_um': round((box[1] + box[3]) / 2 / self.dbu, 4),
                    'box_um': [round(v / self.dbu, 4) for v in box],
                    'pairs': len(ms)})
        for name, layer, req, w, r in self.width_viol:
            out.append({'type': 'width', 'access': False, 'net': name, 'rule': self.ndr_of.get(name),
                        'other': '', 'other_kind': '', 'ndr_shape': 'wire',
                        'layer': layer, 'required_um': req / self.dbu,
                        'actual_um': w / self.dbu,
                        'x_um': round((r[0] + r[2]) / 2 / self.dbu, 4),
                        'y_um': round((r[1] + r[3]) / 2 / self.dbu, 4),
                        'box_um': [round(v / self.dbu, 4) for v in r], 'pairs': 1})
        out.sort(key=lambda v: (v['type'] != 'short', v['access'], v['actual_um'] - v['required_um'],
                                v['net'], v['other'], v['layer'], v['x_um'], v['y_um']))
        return out


def run(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[1])
    ap.add_argument('lefs', nargs='+')
    ap.add_argument('--def', dest='deff', required=True)
    ap.add_argument('--json')
    ap.add_argument('--ndr-def', help='take net->NDR assignment (and rules) from this DEF '
                    '(e.g. the pre-route input) instead of the routed DEF')
    ap.add_argument('--obs', action='store_true', help='also check against macro OBS')
    ap.add_argument('--taper-strict', action='store_true',
                    help='apply the NDR to TAPER segments too (default: DEF semantics, '
                    'a TAPER segment uses the default rule; only shorts are checked)')
    ap.add_argument('--max-print', type=int, default=50)
    args = ap.parse_args(argv)
    t0 = time.time()
    tech = Tech()
    for p in args.lefs:
        parse_lef(p, tech)
    dbu, sec = read_def_sections(args.deff)
    if dbu is None:
        dbu = tech.lef_dbu or 1000
    t1 = time.time()
    ck = Checker(tech, dbu, args)
    ck.parse_def_vias(sec.get('VIAS', []))
    ck.parse_def_ndrs(sec.get('NONDEFAULTRULES', []))
    override = None
    if args.ndr_def:
        odbu, osec = read_def_sections(args.ndr_def)
        if odbu != dbu:
            print('WARNING: --ndr-def DBU %s != %s' % (odbu, dbu))
        tmp = Checker(tech, dbu, args)
        tmp.parse_def_ndrs(osec.get('NONDEFAULTRULES', []))
        for k, v in tmp.def_ndrs.items():
            ck.def_ndrs.setdefault(k, v)
        override = {}
        for st in osec.get('NETS', []):
            if 'NONDEFAULTRULE' not in st:
                continue
            tt = tok(st)
            for q in range(len(tt) - 2):
                if tt[q] == '+' and tt[q + 1] == 'NONDEFAULTRULE':
                    override[tt[1]] = tt[q + 2]
                    break
    nets = sec.get('NETS', [])
    ndr_shapes, nndr = ck.collect_ndr(nets, override)
    if override is None and nndr == 0 and ck.def_ndrs:
        print('WARNING: DEF has NONDEFAULTRULES but no net uses one (writer dropped '
              '+ NONDEFAULTRULE?); try --ndr-def <input.def>')
    ck.build_index(ndr_shapes)
    t2 = time.time()
    if ndr_shapes:
        ck.check_components(sec.get('COMPONENTS', []))
        ck.check_iopins(sec.get('PINS', []))
        ck.check_specialnets(sec.get('SPECIALNETS', []))
        ck.check_nets(nets)
        ck.check_ndr_pairs()
    ck.mark_access()
    t3 = time.time()
    viols = ck.clusters()
    cnt = {'spacing': 0, 'short': 0, 'width': 0}
    acc = {'spacing': 0, 'short': 0, 'width': 0}
    by_layer = {}
    by_other = {}
    nets_bad = set()
    for v in viols:
        cnt[v['type']] += 1
        if v['access']:
            acc[v['type']] += 1
        by_layer[v['layer']] = by_layer.get(v['layer'], 0) + 1
        ok = v['type'] + ':' + (v['other_kind'] or '-')
        by_other[ok] = by_other.get(ok, 0) + 1
        nets_bad.add(v['net'])
    print('ndr_check: %s  dbu=%d  ndr_nets=%d rules_used=%d ndr_shapes=%d foreign_shapes_checked=%d'
          % (args.deff, dbu, nndr, len(set(ck.ndr_of.values())), len(ndr_shapes),
             ck.nshapes_checked))
    for v in viols[:args.max_print]:
        print('%-7s net=%s rule=%s other=%s (%s) layer=%s required=%.4f actual=%.4f at (%.4f, %.4f) um%s'
              % (v['type'].upper(), v['net'], v['rule'], v['other'] or '-', v['other_kind'] or '-',
                 v['layer'], v['required_um'], v['actual_um'], v['x_um'], v['y_um'],
                 ' [pin-access]' if v['access'] else ''))
    if len(viols) > args.max_print:
        print('... %d more (see --json)' % (len(viols) - args.max_print))
    print('summary: spacing=%d short=%d width=%d nets_with_violations=%d'
          % (cnt['spacing'], cnt['short'], cnt['width'], len(nets_bad)))
    print('split: route_spacing=%d route_short=%d pin_access_spacing=%d pin_access_short=%d '
          'taper_segments=%d%s' % (cnt['spacing'] - acc['spacing'], cnt['short'] - acc['short'],
                                   acc['spacing'], acc['short'], ck.ntaper,
                                   ' (NDR applied: --taper-strict)' if args.taper_strict else
                                   ' (default rule, shorts only)'))
    print('by_layer: ' + ' '.join('%s=%d' % kv for kv in sorted(by_layer.items())))
    print('by_type_other: ' + ' '.join('%s=%d' % kv for kv in sorted(by_other.items())))
    print('time: parse=%.1fs ndr=%.1fs check=%.1fs total=%.1fs'
          % (t1 - t0, t2 - t1, t3 - t2, time.time() - t0))
    if args.json:
        with open(args.json, 'w', encoding='utf-8') as f:
            json.dump({'def': args.deff, 'dbu': dbu, 'ndr_nets': nndr,
                       'counts': cnt, 'pin_access_counts': acc, 'taper_segments': ck.ntaper,
                       'by_layer': by_layer, 'by_type_other': by_other,
                       'nets_with_violations': sorted(nets_bad),
                       'violations': viols}, f, indent=1)
    total = cnt['spacing'] + cnt['short'] + cnt['width']
    print('NDR_VIOLATIONS=%d NDR_NETS=%d' % (total, nndr))
    return {'counts': cnt, 'access': acc, 'ntaper': ck.ntaper, 'violations': viols, 'ndr_nets': nndr, 'total': total}


if __name__ == '__main__':
    try:
        run()
    except Exception as e:  # always exit 0, but say what happened
        import traceback
        traceback.print_exc()
        print('NDR_VIOLATIONS=-1 NDR_NETS=-1')
    sys.exit(0)
