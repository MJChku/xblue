# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import os
"""Stream a DEF to GDS with the ORFS layer map, keeping only M5, V5 and M6."""
from pathlib import Path
import pya

platform = Path(os.environ["ASAP7_LEF_DIR"]).parent
tech = pya.Technology()
tech.load(str(platform / "KLayout/asap7.lyt"))
opts = tech.load_layout_options
opts.lefdef_config.lef_files = lefs.split(",")
layout = pya.Layout()
layout.read(def_file, opts)
for index in layout.layer_indexes():
    info = layout.get_info(index)
    if (info.layer, info.datatype) not in ((50, 0), (55, 0), (60, 0)):
        layout.delete_layer(index)
layout.top_cell().flatten(True)
layout.write(output)
