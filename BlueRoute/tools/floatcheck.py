#!/usr/bin/env python3
# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
"""Independent connectivity check of a routed DEF (not brx code, not its audit).

For every regular net, the emitted metal is: each routed wire as a rectangle
(DEF default end extension = half the wire width, or the explicit extension,
width from the LEF layer or the net's NONDEFAULTRULE), each RECT patch, and
each via instance with all rectangles of its definition (DEF VIAS, generated
VIARULE vias included, or a LEF VIA). A via instance joins the layers of its
own rectangles. Terminals are the net's pins: placed component pins (LEF MACRO
PIN PORT rectangles/polygons, transformed by the component's orientation) and
DEF PINS (all ports). Shapes on the same layer connect when they overlap with
positive area or share an edge of positive length; corner-only contact is NOT a
connection. All shapes of one pin form one terminal.

Per net it reports
  floating: a connected component of emitted metal that touches no terminal,
  open:     the terminals fall into more than one component (or a terminal is
            not reached by any metal while the net has two or more terminals).

usage: floatcheck.py --lef A.lef [--lef B.lef ...] --def routed.def[.gz]
                     [--report out.txt] [--nets n1,n2] [--no-rect]
--no-rect ignores every RECT patch of the regular wiring (as OpenROAD's
extract_parasitics does: RCX drops them), so connectivity must come from
paths and vias alone.
Exit status 0 when there is no floating component and no open net, 1 otherwise.
"""
import argparse
import gzip
import re
import sys
from collections import defaultdict

TOKEN = re.compile(r'"[^"]*"|[^\s()]+|\(|\)')


def opentext(path):
    if path.endswith('.gz'):
        return gzip.open(path, 'rt', encoding='utf-8', errors='replace')
    return open(path, encoding='utf-8', errors='replace')


# ---------------------------------------------------------------- LEF
class Lef:
    def __init__(self):
        self.width = {}        # layer -> width (um)
        self.ltype = {}        # layer -> ROUTING / CUT / ...
        self.order = []        # layer order
        self.vias = {}         # name -> [(layer, x1, y1, x2, y2)] in um
        self.macros = {}       # name -> {'size':(w,h), 'origin':(x,y), 'pins':{pin:[(layer, poly or rect)]}}

    def read(self, path):
        with opentext(path) as f:
            lines = f.read().split('\n')
        i, n = 0, len(lines)

        def toks(s):
            s = s.split('#', 1)[0]
            return s.replace(';', ' ; ').split()
        while i < n:
            t = toks(lines[i])
            i += 1
            if not t:
                continue
            if t[0] == 'PROPERTYDEFINITIONS':
                while i < n and toks(lines[i])[:2] != ['END', 'PROPERTYDEFINITIONS']:
                    i += 1
                i += 1
            elif t[0] == 'LAYER' and len(t) >= 2:
                name = t[1]
                if name not in self.ltype:
                    self.order.append(name)
                body = []
                while i < n:
                    u = toks(lines[i])
                    if u[:2] == ['END', name]:
                        i += 1
                        break
                    body.append(lines[i])
                    i += 1
                # statements end at ';' outside quoted strings (LEF58 PROPERTY
                # strings hold ';' and '#' of their own, over several lines);
                # '#' outside a string starts a comment to the end of its line.
                # A layer's width is the statement `WIDTH w ;` alone,
                # SPACINGTABLE rows are not
                stmt = []
                for tok in re.findall(r'"[^"]*"|#[^\n]*|;|[^\s;#"]+', '\n'.join(body)):
                    if tok.startswith('#'):
                        continue
                    if tok != ';':
                        stmt.append(tok)
                        continue
                    if stmt[:1] == ['TYPE'] and len(stmt) == 2:
                        self.ltype[name] = stmt[1]
                    elif stmt[:1] == ['WIDTH'] and len(stmt) == 2 and name not in self.width:
                        self.width[name] = float(stmt[1])
                    stmt = []
            elif t[0] == 'VIA' and len(t) >= 2:
                name = t[1]
                shapes, layer = [], None
                while i < n:
                    u = toks(lines[i])
                    i += 1
                    if u[:2] == ['END', name]:
                        break
                    if not u:
                        continue
                    if u[0] == 'LAYER':
                        layer = u[1]
                    elif u[0] == 'RECT':
                        v = [x for x in u[1:] if x not in (';',)]
                        if v and v[0] == 'MASK':
                            v = v[2:]
                        x1, y1, x2, y2 = map(float, v[:4])
                        shapes.append((layer, min(x1, x2), min(y1, y2), max(x1, x2), max(y1, y2)))
                    elif u[0] == 'POLYGON':
                        v = [x for x in u[1:] if x != ';']
                        if v and v[0] == 'MASK':
                            v = v[2:]
                        pts = list(map(float, v))
                        for r in poly_rects(list(zip(pts[0::2], pts[1::2]))):
                            shapes.append((layer,) + r)
                self.vias[name] = shapes
            elif t[0] == 'VIARULE' and len(t) >= 2:
                name = t[1]
                while i < n and toks(lines[i])[:2] != ['END', name]:
                    i += 1
                i += 1
            elif t[0] == 'MACRO' and len(t) >= 2:
                name = t[1]
                m = {'size': (0.0, 0.0), 'origin': (0.0, 0.0), 'pins': {}}
                while i < n:
                    u = toks(lines[i])
                    i += 1
                    if u[:2] == ['END', name]:
                        break
                    if not u:
                        continue
                    if u[0] == 'SIZE':
                        m['size'] = (float(u[1]), float(u[3]))
                    elif u[0] == 'ORIGIN':
                        m['origin'] = (float(u[1]), float(u[2]))
                    elif u[0] == 'OBS':
                        while i < n and toks(lines[i])[:1] != ['END']:
                            i += 1
                        i += 1
                    elif u[0] == 'PIN':
                        pin = u[1]
                        shapes, layer = [], None
                        while i < n:
                            w = toks(lines[i])
                            i += 1
                            if w[:2] == ['END', pin]:
                                break
                            if not w:
                                continue
                            if w[0] == 'LAYER':
                                layer = w[1]
                            elif w[0] == 'RECT':
                                v = [x for x in w[1:] if x != ';']
                                if v and v[0] == 'MASK':
                                    v = v[2:]
                                x1, y1, x2, y2 = map(float, v[:4])
                                shapes.append((layer, min(x1, x2), min(y1, y2), max(x1, x2), max(y1, y2)))
                            elif w[0] == 'POLYGON':
                                v = [x for x in w[1:] if x != ';']
                                # polygons may continue over several lines
                                while ';' not in w and i < n:
                                    w = toks(lines[i])
                                    i += 1
                                    v += [x for x in w if x != ';']
                                if v and v[0] == 'MASK':
                                    v = v[2:]
                                pts = list(map(float, v))
                                for r in poly_rects(list(zip(pts[0::2], pts[1::2]))):
                                    shapes.append((layer,) + r)
                            elif w[0] == 'VIA':
                                v = [x for x in w[1:] if x != ';']
                                if v and v[0] == 'MASK':
                                    v = v[2:]
                                if v[0] == 'ITERATE':
                                    v = v[1:]
                                x, y, vn = float(v[0]), float(v[1]), v[2]
                                shapes.append(('@VIA', x, y, vn))
                        m['pins'][pin] = shapes
                self.macros[name] = m


def poly_rects(pts):
    """Decompose a rectilinear polygon into rectangles (horizontal slabs)."""
    ys = sorted(set(p[1] for p in pts))
    edges = []
    for k in range(len(pts)):
        (xa, ya), (xb, yb) = pts[k], pts[(k + 1) % len(pts)]
        if xa == xb and ya != yb:
            edges.append((xa, min(ya, yb), max(ya, yb)))
    out = []
    for a, b in zip(ys, ys[1:]):
        ym = (a + b) / 2
        xs = sorted(x for x, lo, hi in edges if lo < ym < hi)
        for k in range(0, len(xs) - 1, 2):
            out.append((xs[k], a, xs[k + 1], b))
    return out


# ---------------------------------------------------------------- transforms
def orient_fn(orient, w, h):
    """Map macro coords (relative to bbox LL) to placed coords offset (bbox LL at 0,0)."""
    return {
        'N': lambda x, y: (x, y),
        'S': lambda x, y: (w - x, h - y),
        'W': lambda x, y: (h - y, x),
        'E': lambda x, y: (y, w - x),
        'FN': lambda x, y: (w - x, y),
        'FS': lambda x, y: (x, h - y),
        'FW': lambda x, y: (y, x),
        'FE': lambda x, y: (h - y, w - x),
    }[orient]


def xform_rect(f, x1, y1, x2, y2):
    ax, ay = f(x1, y1)
    bx, by = f(x2, y2)
    return min(ax, bx), min(ay, by), max(ax, bx), max(ay, by)


# ---------------------------------------------------------------- DEF
class Def:
    def __init__(self, lef):
        self.lef = lef
        self.units = 1000
        self.vias = {}       # name -> [(layer, x1,y1,x2,y2)] in DBU
        self.ndr = {}        # rule -> {layer: width dbu}
        self.comps = {}      # inst -> (macro, x, y, orient)
        self.pins = {}       # pin name -> [(layer, x1,y1,x2,y2)] in DBU
        self.nets = []       # (name, [terms], ndr, [wire items])

    def dbu(self, v):
        return int(round(v * self.units))

    def lefvia(self, name):
        if name in self.vias:
            return self.vias[name]
        if name in self.lef.vias:
            r = [(l, self.dbu(a), self.dbu(b), self.dbu(c), self.dbu(d)) for l, a, b, c, d in self.lef.vias[name]]
            self.vias[name] = r
            return r
        raise KeyError('unknown via ' + name)

    def read(self, path):
        with opentext(path) as f:
            text = f.read()
        m = re.search(r'^\s*UNITS\s+DISTANCE\s+MICRONS\s+(\d+)', text, re.M)
        if m:
            self.units = int(m.group(1))
        self.parse_section(text, 'VIAS', self.parse_vias)
        self.parse_section(text, 'NONDEFAULTRULES', self.parse_ndr)
        self.parse_section(text, 'COMPONENTS', self.parse_comps)
        self.parse_section(text, 'PINS', self.parse_pins)
        self.parse_section(text, 'NETS', self.parse_nets)

    @staticmethod
    def parse_section(text, name, fn):
        m = re.search(r'^\s*%s\s+\d+\s*;' % name, text, re.M)
        if not m:
            return
        e = re.search(r'^\s*END\s+%s\b' % name, text[m.end():], re.M)
        body = text[m.end():m.end() + e.start()]
        # statements start with '-' at line start and end at ';'
        for stmt in re.split(r'(?m)^\s*-\s+', body)[1:]:
            fn(TOKEN.findall(stmt.split(';')[0]))

    def parse_vias(self, t):
        name = t[0]
        shapes = []
        i = 1
        gen = {}
        while i < len(t):
            if t[i] == '+':
                key = t[i + 1]
                i += 2
                if key == 'RECT':
                    layer = t[i]
                    i += 1
                    if t[i] == '+' and t[i + 1] == 'MASK':
                        i += 3
                    nums = [x for x in t[i:i + 8] if x not in '()']
                    x1, y1, x2, y2 = map(int, nums[:4])
                    shapes.append((layer, min(x1, x2), min(y1, y2), max(x1, x2), max(y1, y2)))
                    i += 6
                elif key == 'POLYGON':
                    layer = t[i]
                    i += 1
                    pts = []
                    while i < len(t) and t[i] != '+':
                        if t[i] not in '()':
                            pts.append(int(t[i]))
                        i += 1
                    for r in poly_rects(list(zip(pts[0::2], pts[1::2]))):
                        shapes.append((layer,) + tuple(int(v) for v in r))
                else:
                    vals = []
                    while i < len(t) and t[i] != '+':
                        vals.append(t[i])
                        i += 1
                    gen[key] = vals
            else:
                i += 1
        if 'VIARULE' in gen:
            cw, ch = map(int, gen['CUTSIZE'])
            bot, cut, top = gen['LAYERS']
            sx, sy = map(int, gen['CUTSPACING'])
            bex, bey, tex, tey = map(int, gen['ENCLOSURE'])
            rows, cols = map(int, gen.get('ROWCOL', ['1', '1']))
            ox, oy = map(int, gen.get('ORIGIN', ['0', '0']))
            bo = list(map(int, gen.get('OFFSET', ['0', '0', '0', '0'])))
            aw = cols * cw + (cols - 1) * sx
            ah = rows * ch + (rows - 1) * sy
            shapes.append((bot, ox + bo[0] - aw // 2 - bex, oy + bo[1] - ah // 2 - bey,
                           ox + bo[0] + (aw - aw // 2) + bex, oy + bo[1] + (ah - ah // 2) + bey))
            shapes.append((top, ox + bo[2] - aw // 2 - tex, oy + bo[3] - ah // 2 - tey,
                           ox + bo[2] + (aw - aw // 2) + tex, oy + bo[3] + (ah - ah // 2) + tey))
            for r in range(rows):
                for c in range(cols):
                    x = ox - aw // 2 + c * (cw + sx)
                    y = oy - ah // 2 + r * (ch + sy)
                    shapes.append((cut, x, y, x + cw, y + ch))
        self.vias[name] = shapes

    def parse_ndr(self, t):
        name = t[0]
        w = {}
        for i in range(len(t) - 3):
            if t[i] == 'LAYER' and t[i + 2] == 'WIDTH':
                w[t[i + 1]] = int(t[i + 3])
        self.ndr[name] = w

    def parse_comps(self, t):
        inst, macro = t[0], t[1]
        for i in range(len(t)):
            if t[i] in ('PLACED', 'FIXED', 'COVER') and t[i + 1] == '(':
                self.comps[inst] = (macro, int(t[i + 2]), int(t[i + 3]), t[i + 5])
                return

    def parse_pins(self, t):
        name = t[0]
        ports = []          # list of (shapes, placement)
        cur = None
        i = 1
        while i < len(t):
            if t[i] == '+':
                key = t[i + 1]
                i += 2
                if key == 'PORT':
                    cur = {'shapes': [], 'at': None}
                    ports.append(cur)
                elif key == 'LAYER':
                    if cur is None:
                        cur = {'shapes': [], 'at': None}
                        ports.append(cur)
                    layer = t[i]
                    i += 1
                    while t[i] != '(':
                        i += 1
                    nums = []
                    while len(nums) < 4:
                        if t[i] not in '()':
                            nums.append(int(t[i]))
                        i += 1
                    cur['shapes'].append((layer, nums[0], nums[1], nums[2], nums[3]))
                elif key == 'POLYGON':
                    if cur is None:
                        cur = {'shapes': [], 'at': None}
                        ports.append(cur)
                    layer = t[i]
                    i += 1
                    pts = []
                    while i < len(t) and t[i] != '+':
                        if t[i] not in '()' and t[i].lstrip('-').isdigit():
                            pts.append(int(t[i]))
                        i += 1
                    for r in poly_rects(list(zip(pts[0::2], pts[1::2]))):
                        cur['shapes'].append((layer,) + tuple(int(v) for v in r))
                elif key == 'VIA':
                    if cur is None:
                        cur = {'shapes': [], 'at': None}
                        ports.append(cur)
                    vn = t[i]
                    x, y = int(t[i + 2]), int(t[i + 3])
                    i += 5
                    cur['shapes'].append(('@VIA', x, y, vn))
                elif key in ('PLACED', 'FIXED', 'COVER'):
                    if cur is None:
                        cur = {'shapes': [], 'at': None}
                        ports.append(cur)
                    cur['at'] = (int(t[i + 1]), int(t[i + 2]), t[i + 4])
                    i += 5
            else:
                i += 1
        out = []
        for p in ports:
            if p['at'] is None:
                continue
            x, y, o = p['at']
            f = {'N': lambda a, b: (a, b), 'S': lambda a, b: (-a, -b), 'W': lambda a, b: (-b, a),
                 'E': lambda a, b: (b, -a), 'FN': lambda a, b: (-a, b), 'FS': lambda a, b: (a, -b),
                 'FW': lambda a, b: (b, a), 'FE': lambda a, b: (-b, -a)}[o]
            for s in p['shapes']:
                if s[0] == '@VIA':
                    vx, vy = f(s[1], s[2])
                    for l, a, b, c, d in self.lefvia(s[3]):
                        out.append((l, x + vx + a, y + vy + b, x + vx + c, y + vy + d))
                else:
                    a, b, c, d = xform_rect(f, *s[1:])
                    out.append((s[0], x + a, y + b, x + c, y + d))
        self.pins[name] = out

    def parse_nets(self, t):
        name = t[0]
        terms, i = [], 1
        while i < len(t) and t[i] == '(':
            j = t.index(')', i)
            if j - i >= 3:
                terms.append((t[i + 1], t[i + 2]))
            i = j + 1
        ndr = None
        items = []
        special = False
        while i < len(t):
            if t[i] == '+':
                key = t[i + 1]
                if key == 'NONDEFAULTRULE':
                    ndr = t[i + 2]
                    i += 3
                    continue
                if key in ('ROUTED', 'FIXED', 'COVER', 'NOSHIELD'):
                    i = self.parse_route(t, i + 2, items)
                    continue
                i += 2
            else:
                i += 1
        self.nets.append((name, terms, ndr, items))

    def parse_route(self, t, i, items):
        """Parse one regular wiring statement until the next '+' option or end."""
        layer = None
        pts = []
        width = None

        def flush():
            if layer is not None and len(pts) >= 2:
                items.append(('W', layer, width, list(pts)))
        while i < len(t):
            tok = t[i]
            if tok == '+' and i + 1 < len(t) and t[i + 1] in ('ROUTED', 'FIXED', 'COVER', 'NOSHIELD', 'SHAPE', 'USE',
                                                               'WEIGHT', 'SOURCE', 'PROPERTY', 'NONDEFAULTRULE',
                                                               'ORIGINAL', 'PATTERN', 'ESTCAP', 'FIXEDBUMP',
                                                               'FREQUENCY', 'SUBNET', 'XTALK', 'SHIELDNET',
                                                               'VPIN', 'TAPER', 'TAPERRULE', 'STYLE'):
                if t[i + 1] in ('SHAPE', 'STYLE', 'TAPERRULE'):
                    i += 3
                    continue
                if t[i + 1] == 'TAPER':
                    i += 2
                    continue
                break
            if tok == 'NEW':
                flush()
                layer, pts, width = None, [], None
                i += 1
                continue
            if layer is None:
                layer = tok
                i += 1
                if i < len(t) and t[i].lstrip('-').isdigit():
                    width = int(t[i])
                    i += 1
                continue
            if tok == 'TAPER':
                i += 1
                continue
            if tok == 'TAPERRULE' or tok == 'STYLE' or tok == 'MASK':
                i += 2
                continue
            if tok == '(':
                j = t.index(')', i)
                v = t[i + 1:j]
                px = pts[-1][0] if v[0] == '*' else int(v[0])
                py = pts[-1][1] if v[1] == '*' else int(v[1])
                ext = int(v[2]) if len(v) > 2 else None
                pts.append((px, py, ext))
                i = j + 1
                continue
            if tok == 'RECT':
                j = t.index(')', i)
                v = [int(x) for x in t[i + 2:j]]
                x, y = pts[-1][0], pts[-1][1]
                items.append(('R', layer, x + v[0], y + v[1], x + v[2], y + v[3]))
                pts = []
                i = j + 1
                continue
            if tok == 'VIRTUAL':
                i += 1
                continue
            # a via name after a point; the path may continue on the via's other layer
            if pts:
                x, y = pts[-1][0], pts[-1][1]
                orient = 'N'
                i += 1
                if i < len(t) and t[i] in ('N', 'S', 'E', 'W', 'FN', 'FS', 'FE', 'FW'):
                    orient = t[i]
                    i += 1
                items.append(('V', tok, x, y, orient))
                flush()
                other = [l for l, *_ in self.lefvia(tok) if self.lef.ltype.get(l) == 'ROUTING' and l != layer]
                layer = other[0] if other else layer
                pts = [(x, y, None)]
                continue
            i += 1
        flush()
        return i


# ---------------------------------------------------------------- connectivity
class DSU:
    def __init__(self, n):
        self.p = list(range(n))

    def find(self, a):
        p = self.p
        while p[a] != a:
            p[a] = p[p[a]]
            a = p[a]
        return a

    def union(self, a, b):
        a, b = self.find(a), self.find(b)
        if a != b:
            self.p[max(a, b)] = min(a, b)


def touches(a, b):
    ox = min(a[2], b[2]) - max(a[0], b[0])
    oy = min(a[3], b[3]) - max(a[1], b[1])
    return ox >= 0 and oy >= 0 and (ox > 0 or oy > 0)


def check_net(dfn, lef, name, terms, ndr, items):
    """Return (floating components, open?) for one net."""
    rects = []      # (layer, x1, y1, x2, y2, node)
    nodes = []      # node kinds: ('T', term) or ('M', description)
    def node(kind):
        nodes.append(kind)
        return len(nodes) - 1
    width = dict(lef_width_dbu(dfn, lef))
    if ndr and ndr in dfn.ndr:
        width.update(dfn.ndr[ndr])
    # terminals
    term_nodes = []
    for inst, pin in terms:
        if inst == 'PIN':
            shapes = dfn.pins.get(pin, [])
        else:
            shapes = comp_pin_shapes(dfn, lef, inst, pin)
        k = node(('T', inst, pin))
        term_nodes.append(k)
        for s in shapes:
            if lef.ltype.get(s[0]) == 'ROUTING':
                rects.append(s + (k,))
    # emitted metal
    for it in items:
        if it[0] == 'W':
            _, layer, w, pts = it
            hw = (w if w is not None else width.get(layer, 0))
            for (xa, ya, ea), (xb, yb, eb) in zip(pts, pts[1:]):
                h = hw // 2
                ea = h if ea is None else ea
                eb = h if eb is None else eb
                if xa == xb:
                    lo, hi = (ya, yb) if ya <= yb else (yb, ya)
                    elo, ehi = (ea, eb) if ya <= yb else (eb, ea)
                    r = (layer, xa - h, lo - elo, xa + (hw - h), hi + ehi)
                else:
                    lo, hi = (xa, xb) if xa <= xb else (xb, xa)
                    elo, ehi = (ea, eb) if xa <= xb else (eb, ea)
                    r = (layer, lo - elo, ya - h, hi + ehi, ya + (hw - h))
                k = node(('M', 'wire', layer, xa, ya, xb, yb))
                rects.append(r + (k,))
        elif it[0] == 'R':
            _, layer, x1, y1, x2, y2 = it
            k = node(('M', 'rect', layer, x1, y1, x2, y2))
            rects.append((layer, x1, y1, x2, y2, k))
        else:
            _, vn, x, y, orient = it
            k = node(('M', 'via', vn, x, y))
            f = {'N': lambda a, b: (a, b), 'S': lambda a, b: (-a, -b), 'W': lambda a, b: (-b, a),
                 'E': lambda a, b: (b, -a), 'FN': lambda a, b: (-a, b), 'FS': lambda a, b: (a, -b),
                 'FW': lambda a, b: (b, a), 'FE': lambda a, b: (-b, -a)}[orient]
            for l, a, b, c, d in dfn.lefvia(vn):
                if lef.ltype.get(l) != 'ROUTING':
                    continue
                a2, b2, c2, d2 = xform_rect(f, a, b, c, d)
                rects.append((l, x + a2, y + b2, x + c2, y + d2, k))
    dsu = DSU(len(nodes))
    # pairwise contact per layer, bucketed on a coarse grid
    bylayer = defaultdict(list)
    for r in rects:
        bylayer[r[0]].append(r)
    for layer, rs in bylayer.items():
        if len(rs) < 64:
            for a in range(len(rs)):
                ra = rs[a]
                for b in range(a + 1, len(rs)):
                    rb = rs[b]
                    if ra[5] != rb[5] and touches(ra[1:5], rb[1:5]):
                        dsu.union(ra[5], rb[5])
            continue
        # sweep on x
        order = sorted(range(len(rs)), key=lambda q: rs[q][1])
        active = []
        for q in order:
            r = rs[q]
            active = [a for a in active if rs[a][3] >= r[1]]
            for a in active:
                ra = rs[a]
                if ra[5] != r[5] and touches(ra[1:5], r[1:5]):
                    dsu.union(ra[5], r[5])
            active.append(q)
    # classify
    touched_terms = set()
    comp_terms = defaultdict(set)
    comp_metal = defaultdict(list)
    for k, kind in enumerate(nodes):
        root = dsu.find(k)
        if kind[0] == 'T':
            comp_terms[root].add(k)
        else:
            comp_metal[root].append(kind)
    floating = []
    for root, metal in comp_metal.items():
        if not comp_terms.get(root):
            floating.append(metal)
    # open: terminals in several components that hold metal, or unreached terminals
    groups = set()
    for root, ts in comp_terms.items():
        groups.add(root)
    is_open = len(term_nodes) >= 2 and len(groups) > 1
    return floating, is_open, len(groups)


def lef_width_dbu(dfn, lef):
    # per DEF: its own UNITS
    if getattr(dfn, '_lw', None) is None:
        dfn._lw = {l: dfn.dbu(w) for l, w in lef.width.items()}
    return dfn._lw


_pincache = {}


def comp_pin_shapes(dfn, lef, inst, pin):
    key = (inst, pin)
    if key in _pincache:
        return _pincache[key]
    out = []
    c = dfn.comps.get(inst)
    if c:
        macro, x, y, o = c
        m = lef.macros.get(macro)
        if m and pin in m['pins']:
            w, h = m['size']
            f = orient_fn(o, dfn.dbu(w), dfn.dbu(h))
            ox, oy = dfn.dbu(m['origin'][0]), dfn.dbu(m['origin'][1])
            for s in m['pins'][pin]:
                if s[0] == '@VIA':
                    for l, a, b, cc, d in dfn.lefvia(s[3]):
                        vx, vy = dfn.dbu(s[1]) + ox, dfn.dbu(s[2]) + oy
                        r = xform_rect(f, vx + a, vy + b, vx + cc, vy + d)
                        out.append((l, x + r[0], y + r[1], x + r[2], y + r[3]))
                else:
                    r = xform_rect(f, dfn.dbu(s[1]) + ox, dfn.dbu(s[2]) + oy, dfn.dbu(s[3]) + ox, dfn.dbu(s[4]) + oy)
                    out.append((s[0], x + r[0], y + r[1], x + r[2], y + r[3]))
    _pincache[key] = out
    return out


def describe(metal):
    xs, ys, layers = [], [], set()
    for m in metal:
        if m[1] == 'wire':
            layers.add(m[2]); xs += [m[3], m[5]]; ys += [m[4], m[6]]
        elif m[1] == 'rect':
            layers.add(m[2]); xs += [m[3], m[5]]; ys += [m[4], m[6]]
        elif m[1] == 'via':
            layers.add(m[2]); xs.append(m[3]); ys.append(m[4])
        else:
            layers.add(m[1]); xs.append(m[2]); ys.append(m[3])
    kinds = defaultdict(int)
    for m in metal:
        kinds[m[1] if m[1] in ('wire', 'rect', 'via') else 'point'] += 1
    return '%s bbox=(%d %d %d %d) %s' % ('/'.join(sorted(layers)), min(xs), min(ys), max(xs), max(ys),
                                         ' '.join('%s=%d' % kv for kv in sorted(kinds.items())))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--lef', action='append', required=True)
    ap.add_argument('--def', dest='deff', required=True)
    ap.add_argument('--report')
    ap.add_argument('--nets')
    ap.add_argument('--no-rect', action='store_true', help='ignore RECT patches (what RCX keeps)')
    a = ap.parse_args()
    lef = Lef()
    for p in a.lef:
        lef.read(p)
    dfn = Def(lef)
    dfn.read(a.deff)
    only = set(a.nets.split(',')) if a.nets else None
    nfloat = nopen = nnets = 0
    lines = []
    for name, terms, ndr, items in dfn.nets:
        if only and name not in only:
            continue
        nnets += 1
        if a.no_rect:
            items = [it for it in items if it[0] != 'R']
        if not items:
            if len(terms) >= 2:
                nopen += 1
                lines.append('OPEN %s unrouted terms=%d' % (name, len(terms)))
            continue
        floating, is_open, groups = check_net(dfn, lef, name, terms, ndr, items)
        for m in floating:
            nfloat += 1
            lines.append('FLOAT %s %s' % (name, describe(m)))
        if is_open:
            nopen += 1
            lines.append('OPEN %s components_with_terminals=%d terms=%d' % (name, groups, len(terms)))
    summary = 'floatcheck%s nets=%d floating=%d open_nets=%d' % (' no-rect' if a.no_rect else '', nnets, nfloat, nopen)
    if a.report:
        with open(a.report, 'w', encoding='utf-8') as f:
            f.write('\n'.join(lines + [summary]) + '\n')
    for l in lines[:50]:
        print(l)
    if len(lines) > 50:
        print('... %d more lines' % (len(lines) - 50))
    print(summary)
    return 1 if nfloat or nopen else 0


if __name__ == '__main__':
    sys.exit(main())
