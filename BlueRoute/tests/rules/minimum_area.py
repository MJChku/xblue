# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
from fixtures import layers,wire
def cases():
    for l,_,_,_,_,m in layers:
        for length in (m-1,m):
            yield f'{l} length {length}', [('a',[wire(l,0,length)])], l, length<m
