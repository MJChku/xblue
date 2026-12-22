# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
"""Run inside KLayout's Python interpreter. Each named cell is an isolated probe."""
import pya

layout = pya.Layout()
layout.dbu = 0.00025
top = layout.create_cell("probes")
cases = 0

def example(name, boxes):
    global cases
    cell = layout.create_cell(name)
    for layer, x1, y1, x2, y2 in boxes:
        cell.shapes(layout.layer(layer, 0)).insert(pya.Box(x1*4, y1*4, x2*4, y2*4))
    cases += 1
    top.insert(pya.CellInstArray(cell.cell_index(), pya.Trans(16000 * cases, 0)))

for overlap in (43, 44, 45):
    example("m4_overlap_" + str(overlap), [(40,0,0,120,24),(40,120-overlap,48,210,72)])
for gap in (39, 42, 47, 48, 49):
    example("m4_offgrid_" + str(gap), [(40, 0, 0, 104, 24), (40, 122, 24+gap, 242, 48+gap)])
for dx in (36, 38, 39, 40):
    boxes=[]
    for x,y in ((0,0),(dx,36)):
        boxes.extend(((21,x-9,y-9,x+9,y+9),(19,x-9,y-20,x+9,y+20),(20,x-30,y-9,x+9,y+9)))
    example("v1_diag_"+str(dx),boxes)
for name,x1,x2 in (("default",-23,23),("left",-12,34),("right",-34,12),("both",-12,12)):
    example("v5_"+name,[(50,-12,-27,12,27),(55,-12,-16,12,16),(60,x1,-16,x2,16)])
# A DEF stream places the named via in a child cell and wires in its parent.
# Measure the merged polygon too, for a through wire and for a route endpoint.
for name,lo,hi in (("left_at_end",-12,180),("left_inside",-180,180),("right_at_end",-180,12)):
    kind="v5_right" if name.startswith("right") else "v5_left"
    x=16000*(cases+1)
    parent=layout.create_cell("wire_"+name)
    parent.insert(pya.CellInstArray(layout.cell_by_name(kind),pya.Trans()))
    parent.shapes(layout.layer(60,0)).insert(pya.Box(lo*4,-64,hi*4,64))
    top.insert(pya.CellInstArray(parent.cell_index(),pya.Trans(x,0)))
    cases+=1
for length in (96,2400):
    cell=layout.create_cell("both_ends_"+str(length))
    cell.insert(pya.CellInstArray(layout.cell_by_name("v5_left"),pya.Trans()))
    cell.insert(pya.CellInstArray(layout.cell_by_name("v5_right"),pya.Trans(length*4,0)))
    cell.shapes(layout.layer(60,0)).insert(pya.Box(-48,-64,(length+12)*4,64))
    top.insert(pya.CellInstArray(cell.cell_index(),pya.Trans(16000*(cases+1),0)))
    cases+=1
layout.write(output)
