#!/usr/bin/env python3
# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
"""Crop a placed (unrouted) DEF to a small window, keeping absolute coordinates.

The die area, tracks, rows, GCELLGRID, vias and NDRs are kept unchanged so
worker-window boundaries stay where they are in the full design. Components
whose origin lies in the window are kept. Each net keeps only its terminals on
kept components; nets left with fewer than two terminals are dropped. Special
net elements are kept when they touch the window (plus margin), unclipped.

usage: crop_def.py IN.def[.zst] OUT.def X0 Y0 X1 Y1 [--margin DBU] [--nets a,b,..] [--keep c,d,..]

--keep retains the named components wherever their origin lies (e.g. a macro
whose boundary pins are inside the window).
"""
import argparse
import re
import subprocess
import sys


def lines(path):
    if path.endswith('.zst'):
        p = subprocess.Popen(['zstd', '-dc', path], stdout=subprocess.PIPE)
        for raw in p.stdout:
            yield raw.decode('utf-8')
        p.wait()
    else:
        with open(path, encoding='utf-8') as f:
            yield from f


def records(it):
    buf = []
    for line in it:
        buf.append(line)
        if line.rstrip().endswith(';'):
            yield ''.join(buf)
            buf = []
        elif line.strip().startswith('END '):
            yield ''.join(buf)
            buf = []


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('inp')
    ap.add_argument('out')
    ap.add_argument('box', type=int, nargs=4)
    ap.add_argument('--margin', type=int, default=2000)
    ap.add_argument('--nets', default='', help='only keep these nets (comma separated)')
    ap.add_argument('--keep', default='', help='also keep these components (comma separated)')
    a = ap.parse_args()
    x0, y0, x1, y1 = a.box
    only = set(filter(None, a.nets.split(',')))
    extra = set(filter(None, a.keep.split(',')))
    m = a.margin
    out = []
    section = None
    kept = set()
    counts = {}
    src = lines(a.inp)
    for line in src:
        head = line.split()[0] if line.strip() else ''
        if head in ('COMPONENTS', 'PINS', 'SPECIALNETS', 'NETS') and line.rstrip().endswith(';'):
            section = head
            body = []
            for rec in records(src):
                if rec.strip().startswith('END ' + section):
                    break
                body.append(rec)
            if section == 'COMPONENTS':
                keep = []
                for rec in body:
                    mm = re.search(r'\(\s*(-?\d+)\s+(-?\d+)\s*\)', rec)
                    if rec.split()[1] in extra or (mm and x0 <= int(mm[1]) <= x1 and y0 <= int(mm[2]) <= y1):
                        keep.append(rec)
                        kept.add(rec.split()[1])
            elif section == 'PINS':
                keep = [r for r in body if re.search(r'USE\s+(POWER|GROUND)', r)]
            elif section == 'SPECIALNETS':
                keep = [crop_special(rec, x0 - m, y0 - m, x1 + m, y1 + m) for rec in body]
                keep = [r for r in keep if r]
            else:
                keep = []
                for rec in body:
                    name = rec.split()[1]
                    if only and name not in only:
                        continue
                    terms = re.findall(r'\(\s*(\S+)\s+(\S+)\s*\)', rec.split('+')[0])
                    inside = [t for t in terms if t[0] in kept]
                    if len(inside) < 2:
                        continue
                    rest = rec[rec.index('+'):] if '+' in rec else ';\n'
                    rest = re.sub(r'\+\s*(ROUTED|FIXED|COVER|NOSHIELD)\b[^+;]*', '', rest)
                    keep.append('    - %s %s %s' % (name, ' '.join('( %s %s )' % t for t in inside),
                                                    rest.strip() + '\n'))
            counts[section] = len(keep)
            out.append('%s %d ;\n' % (section, len(keep)))
            out.extend(r if r.endswith('\n') else r + '\n' for r in keep)
            out.append('END %s\n' % section)
            continue
        out.append(line)
    # A blockage tied to a dropped component would make the crop unreadable.
    def drop_owner(m):
        return m[0] if m[1] in kept else ''
    out = [re.sub(r'\s*\+\s*COMPONENT\s+(\S+)', drop_owner, r) if r.lstrip().startswith('- PLACEMENT') else r
           for r in out]
    with open(a.out, 'w', encoding='utf-8') as f:
        f.writelines(out)
    print(counts, file=sys.stderr)


def crop_special(rec, x0, y0, x1, y1):
    first, _, rest = rec.partition('+ ROUTED')
    # Keep only global connections; instance references may have been cropped.
    first = re.sub(r'\(\s*(?!\*|PIN\b)\S+\s+\S+\s*\)', '', first)
    if not rest:
        return first.rstrip() + '\n'
    body = rest.rstrip().rstrip(';')
    parts = re.split(r'\s+NEW\s+', body)
    keep = []
    for part in parts:
        pts = re.findall(r'\(\s*(\S+)\s+(\S+)(?:\s+\S+)?\s*\)', part)
        xs, ys, px, py = [], [], None, None
        for x, y in pts:
            px = int(x) if x != '*' else px
            py = int(y) if y != '*' else py
            xs.append(px)
            ys.append(py)
        if xs and min(xs) <= x1 and max(xs) >= x0 and min(ys) <= y1 and max(ys) >= y0:
            keep.append(part.strip())
    if not keep:
        return None
    return first.rstrip() + '\n      + ROUTED ' + '\n      NEW '.join(keep) + ' ;\n'


if __name__ == '__main__':
    main()
