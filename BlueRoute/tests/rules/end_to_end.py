# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
from fixtures import layers,wire
def cases():
    for l,p,w,_,_,_ in layers:
        g=31 if l in ('M2','M3') else 40
        for gap in (g-1,g):
            yield f'{l} end gap {gap}', [('a',[wire(l,-300,0)]),('b',[wire(l,gap,300)]),('c',[wire(l,-300,300,p)])], l, gap<g
