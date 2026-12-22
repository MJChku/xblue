# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
from fixtures import layers,wire
def cases():
    for l,_,w,g,_,_ in layers:
        for gap in (g-1,g):
            yield f'{l} gap {gap}', [('a',[wire(l,-300,0)]),('b',[wire(l,gap,300)])], l, gap<g
