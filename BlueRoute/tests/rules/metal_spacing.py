# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
from fixtures import layers,wire
def cases():
    for l,_,w,_,_,_ in layers:
        for gap in (w-1,w):
            yield f'{l} lateral gap {gap}', [('a',[wire(l,-300,300)]),('b',[wire(l,-300,300,w+gap)])], l, gap<w
