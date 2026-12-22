# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
def cases():
    for v,l,dx,dy,b in [('VIA12','V1',35,0,True),('VIA12','V1',36,0,False),
                        ('VIA23','V2',36,0,False),('VIA34','V3',36,48,True),
                        ('VIA45','V4',48,48,True),('VIA56','V5',48,64,False),
                        ('VIA67','V6',64,64,False)]:
        yield f'{v} displacement {dx},{dy}', [('a',[('V',v,0,0)]),('b',[('V',v,dx,dy)])], l,b
