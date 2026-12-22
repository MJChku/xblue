# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
from fixtures import layers
def cases():
    for l,_,w,_,_,_ in layers:
        for width in (w-1,w):
            size=(width,300) if l in ('M3','M5','M7') else (300,width)
            yield f'{l} width {width}', [('a',[('R',l,0,0,*size)])], l, width<w
