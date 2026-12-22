# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import os
"""Stream an actual BRX pin-access DEF into GDS using the ORFS layer map."""
from pathlib import Path
import pya

platform = Path(os.environ["ASAP7_LEF_DIR"]).parent
tech = pya.Technology()
tech.load(str(platform / "KLayout/asap7.lyt"))
opts = tech.load_layout_options
opts.lefdef_config.lef_files = [str(platform / "lef/asap7_tech_1x_201209.lef"), str(Path(cell_lef).resolve())]
layout = pya.Layout()
layout.read(def_file, opts)
layout.write(output)
