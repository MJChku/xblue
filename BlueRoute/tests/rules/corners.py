# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
from fixtures import layers,wire
def cases():
    for l,p,_,_,c,_ in layers:
        for gap in (-1,0,c-1,c):
            yield f'{l} stagger {gap}', [('a',[wire(l,-300,0)]),('b',[wire(l,gap,300,p)])], l, 0<=gap<c
