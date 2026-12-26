#!/usr/bin/env python3
# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
"""SPEF connectivity: per *D_NET, every *CONN pin must be reachable from the
first one through *RES. Based on lead-3dclk's /dev/shm/3dclk/sta/spefconn.py
(2026-12-25); the reachability rule is unchanged.

usage: spefconn.py OUT.spef [--def ROUTED.def] [--min-nets N]
With --def, the SPEF must hold every net the DEF routes (a regular net with
ROUTED/FIXED/COVER wiring and two or more connections) exactly once, under
its DEF name after *NAME_MAP, and each such net's *CONN must list every DEF
connection: ( PIN p ) as *P p, ( inst pin ) as *I inst<delimiter>pin.
Last line: "nets N with unreached pins M".
Exit status: 0 when every net is connected; 1 when a net has an unreached
pin; 2 when the SPEF is unreadable, has no *SPEF header, no *D_NET, a
*D_NET without *END (truncated), fewer than --min-nets nets, or (with --def)
a routed net missing or duplicated, or a terminal missing from its *CONN.
"""
import argparse
import collections
import re
import sys


def norm(name):
    # SPEF and DEF escape bus and hierarchy characters differently
    return name.replace('\\', '')


def run(path, maxshow=5):
    cur = None; sec = None; bad = 0; tot = 0; shown = 0; header = False
    pins = []; adj = collections.defaultdict(set)
    names = {}; delim = ':'; nets = []  # (D_NET name, [(kind, pin)])
    with open(path, encoding='utf-8') as f:
        for line in f:
            w = line.split()
            if not w:
                continue
            if w[0] == '*SPEF':
                header = True
            if w[0] == '*DELIMITER' and len(w) > 1:
                delim = w[1]
            if w[0] == '*NAME_MAP':
                sec = '*NAME_MAP'
                continue
            if sec == '*NAME_MAP' and len(w) >= 2 and re.fullmatch(r'\*\d+', w[0]) and not cur:
                names[w[0]] = w[1]
                continue
            if w[0] == '*D_NET':
                if cur:
                    raise ValueError('*D_NET %s has no *END' % cur)
                cur = w[1]; pins = []; adj = collections.defaultdict(set); sec = None
                conns = []
                continue
            if w[0] in ('*CONN', '*CAP', '*RES', '*PORTS'):
                sec = w[0]
                continue
            if w[0] == '*END' and cur:
                tot += 1
                nets.append((cur, conns))
                if pins:
                    seen = {pins[0]}; st = [pins[0]]
                    while st:
                        x = st.pop()
                        for y in adj[x]:
                            if y not in seen:
                                seen.add(y); st.append(y)
                    miss = [p for p in pins if p not in seen]
                    if miss:
                        bad += 1
                        if shown < maxshow:
                            print(cur, 'driver?', pins[0], 'unreached', miss[:4]); shown += 1
                cur = None
                continue
            if cur and sec == '*CONN' and w[0] in ('*P', '*I') and len(w) >= 2:
                pins.append(w[1])
                conns.append((w[0][1], w[1]))
            elif cur and sec == '*RES' and len(w) >= 4:
                adj[w[1]].add(w[2]); adj[w[2]].add(w[1])
    if cur:
        raise ValueError('*D_NET %s has no *END (truncated SPEF)' % cur)
    if not header:
        raise ValueError('no *SPEF header')

    def resolve(name):
        if name.startswith('*'):
            head, sep, tail = name.partition(delim)
            return names.get(head, head) + sep + tail
        return name
    resolved = [(norm(resolve(n)), {(k, norm(resolve(p))) for k, p in c}) for n, c in nets]
    return tot, bad, resolved, delim


def expected(path):
    """{net: {(kind, terminal)}} for the nets the DEF routes."""
    text = open(path, encoding='utf-8').read()
    m = re.search(r'(?ms)^\s*NETS\s+\d+\s*;(.*?)^\s*END\s+NETS', text)
    if not m:
        raise ValueError('%s: no NETS section' % path)
    out = {}
    for stmt in re.split(r'(?m)^\s*-\s+', m.group(1))[1:]:
        stmt = stmt.split(';')[0]
        name = stmt.split(None, 1)[0]
        head = stmt.split('+', 1)[0]
        conns = re.findall(r'\(\s*(\S+)\s+(\S+)\s*\)', head)
        if len(conns) < 2 or not re.search(r'\+\s*(ROUTED|FIXED|COVER)\b', stmt):
            continue
        if name in out:
            raise ValueError('%s: net %s twice' % (path, name))
        out[norm(name)] = {('P', norm(p)) if inst == 'PIN' else ('I', norm(inst) + '\0' + norm(p))
                           for inst, p in conns if inst != '*'}
    return out


def compare(want, got, delim, maxshow=5):
    errors = []
    seen = collections.Counter(n for n, _ in got)
    for n, c in seen.items():
        if c > 1 and n in want:
            errors.append('net %s appears %d times' % (n, c))
    have = {n: c for n, c in got}
    for n in sorted(want):
        if n not in have:
            errors.append('net %s missing' % n)
            continue
        miss = sorted(t.replace('\0', delim) for k, t in
                      ((k, t) for k, t in want[n]) if (k, t.replace('\0', delim)) not in have[n])
        if miss:
            errors.append('net %s: %d terminal(s) missing from *CONN, e.g. %s' % (n, len(miss), ' '.join(miss[:3])))
    for e in errors[:maxshow]:
        print('spefconn: error:', e)
    return len(errors)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('spef')
    ap.add_argument('--def', dest='defn')
    ap.add_argument('--min-nets', type=int, default=1)
    a = ap.parse_args()
    try:
        tot, bad, got, delim = run(a.spef)
        want = expected(a.defn) if a.defn else None
    except (OSError, ValueError, UnicodeDecodeError) as e:
        print('spefconn: error:', e)
        return 2
    errors = compare(want, got, delim) if want is not None else 0
    print('nets', tot, 'with unreached pins', bad)
    if tot < a.min_nets:
        print('spefconn: error: %d nets, expected at least %d' % (tot, a.min_nets))
        return 2
    if errors:
        print('spefconn: error: %d net(s) missing, duplicated or incomplete against %s' % (errors, a.defn))
        return 2
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
