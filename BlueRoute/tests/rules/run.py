# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
"""Probe the installed checker, including clean and failing sides of rule boundaries."""
import json, os, sys
from pathlib import Path
os.environ['PROBE_TILE']='23940'
root=Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import probe
import short_side, enclosure
import corners,cut_spacing,end_to_end,eol_keepout,metal_spacing,minimum_area,minimum_width
def main():
    names=[]; tiles=[]
    for mod,typ in [(corners,'Corner Spacing'),(cut_spacing,None),(end_to_end,'Lef58SpacingEndOfLine'),
                    (eol_keepout,'Lef58EolKeepOut'),(metal_spacing,'Metal Spacing'),
                    (minimum_area,'Min Area'),(minimum_width,'Min Width'),(enclosure,None)]:
        for desc,items,layer,expected in mod.cases():
            # Avoid halo-edge partial observations in the intrinsic rule tests.
            placed=[]
            for n,shapes in items:
                placed.append((n,[tuple(v+1000 if i in ((2,3) if s[0]=='V' else (2,3,4,5)) else v
                                        for i,v in enumerate(s)) for s in shapes]))
            tiles.append(placed); names.append((typ,desc,layer,expected))
    for desc,items,layer,expected in short_side.cases():
        tiles.append(items); names.append(('Lef58EolKeepOut',desc,layer,expected))
    dest=root/'runs/round2/rules'
    rows=[]
    for (typ,label,layer,want),markers in zip(names,probe.run(tiles,keep=str(dest),threads=8)):
        seen=sorted(set(r[0] for r in markers if layer=='*' or r[1]==layer))
        got=typ in seen if typ else bool(seen)
        rows.append(dict(rule=typ or ('Via enclosure' if layer=='*' else 'Cut spacing'),case=label,expected=want,observed=seen,ok=got==want))
    (dest/'results.json').write_text(json.dumps(rows,indent=2)+'\n')
    for r in rows:
        if not r['ok']: print(r)
    print(f"{sum(r['ok'] for r in rows)}/{len(rows)} probe assertions passed")
    return all(r['ok'] for r in rows)
if __name__=='__main__': sys.exit(0 if main() else 1)
