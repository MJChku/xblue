# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
"""Count each probe cell's native deck items; fail on changed boundaries."""
import collections,json,sys,xml.etree.ElementTree as ET
markers=collections.defaultdict(collections.Counter)
for item in ET.parse(sys.argv[1]).findall(".//items/item"):
    markers[item.findtext("cell")][item.findtext("category").strip("'")]+=1
expected={"m4_overlap_43":{"M4.S.5":2},"m4_overlap_44":{},"m4_overlap_45":{},
          "v1_diag_36":{"V1.S.4":1},"v1_diag_38":{"V1.S.4":1},"v1_diag_39":{"M2.S.6":1},
          "v1_diag_40":{"M2.S.6":1},"v5_default":{"V5.M6.AUX.2":1},
          "v5_left":{},"v5_right":{},"v5_both":{"M6.W.5":2},
          "wire_left_at_end":{},"wire_right_at_end":{},"wire_left_inside":{"V5.M6.AUX.2":1}}
for distance in (96,2400):
    expected["both_ends_"+str(distance)] = {"V5.M6.AUX.2": 2}
for gap in (39,42,47,48,49):
    expected["m4_offgrid_"+str(gap)] = {"M4.S.3": 2} if gap < 48 else {}
observed={c:dict(markers[c]) for c in sorted(set(markers)|expected.keys())}
print(json.dumps(observed,indent=2))
if any(observed[k]!=v for k,v in expected.items()):sys.exit("probe counts changed")
