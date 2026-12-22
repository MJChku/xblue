# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
from fixtures import wire
def cases():
    # The via aggregate reaches the worker through M5. Its M6 landing is
    # only 46 nm long there, and its side forms an EOL edge below 50 nm.
    x,y=1000,34
    for gap in (-56,-55,-54,0,54,55,56):
        a=[('V','VIA56',x,y),wire('M6',x-27,x+300,y),wire('M5',y-90,y+90,x)]
        b=[wire('M6',x+gap,x+400,y-64)]
        yield f'M6 exposed VIA56 side, end offset {gap}', [('a',a),('b',b)], 'M6', -55<gap<55
