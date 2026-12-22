# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
"""DRT test wires have explicit zero extensions so all endpoints are physical metal edges."""
def wire(l,a,b,t=0):
    if l in ('M3','M5','M7'):
        return ('W',l,t,a,t,b,0,0)
    return ('W',l,a,t,b,t,0,0)

layers = [('M2',36,18,31,20,37),('M3',36,18,31,20,37),('M4',48,24,48,40,84),
          ('M5',48,24,48,40,84),('M6',64,32,48,40,69),('M7',64,32,48,40,69)]
