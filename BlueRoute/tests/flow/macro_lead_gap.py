# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
"""leon3_vta_noc crop: net51150 leaves two vta_q_512x128 PORT_W_WR_EN pins.

The private M4 lead of PORT_W_WR_EN[1] ends in a VIA45 pad at x=284.195. A
routed M4 run of the same net on the same track starts at a VIA34 pad at
x=284.206. The fit treats the lead as the net's own metal, so the writer
must fill a same-net gap shorter than the same-track gap S (R1). Before the
fix DRT reported Metal Spacing, Lef58SpacingEndOfLine and three
Lef58EolKeepOut markers on that 11 nm gap."""
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import probe
import os
import shutil
if not shutil.which(probe.OR):
    print("macro-lead-gap: SKIP (set OPENROAD to an OpenROAD binary)"); sys.exit(0)

platform = Path(os.environ["ASAP7_LEF_DIR"])
lefs = [platform / "asap7_tech_1x_201209.lef", platform / "asap7sc7p5t_28_R_1x_220121a.lef",
        platform / "asap7sc7p5t_28_L_1x_220121a.lef", root / "tests" / "flow" / "vta_q_512x128.lef"]
work = root / "build" / "macro-lead-gap"
work.mkdir(parents=True, exist_ok=True)
routed = work / "routed.def"
args = [str(root / "brx"), "--threads", "4", "--def", str(root / "tests" / "flow" / "macro-lead-gap.def"),
        "--out", str(routed)]
for lef in lefs:
    args += ["--lef", str(lef)]
with (work / "brx.log").open("w", encoding="utf-8") as log:
    subprocess.run(args, stdout=log, stderr=log, check=True)
text = routed.read_text(encoding="utf-8")
net = re.search(r"^ *- net51150 .*?;\s*$", text, re.M | re.S)[0]
# The lead and the run on row 617.196 must be one wire.
rows = [r for r in re.findall(r"M4 \( (\d+) 617196 \) \( (\d+) 617196 \)", net) if int(r[0]) < 290000]
assert rows == [("284014", "284279")], rows
report = work / "drc.rpt"
report.unlink(missing_ok=True)
tcl = work / "drc.tcl"
tcl.write_text("set_thread_count 4\n" + "".join(f"read_lef {{{lef}}}\n" for lef in lefs) +
               f"read_def {{{routed}}}\n"
               f"drt::check_drc -box {{278000 610000 292000 625000}} -output_file {{{report}}}\n",
               encoding="utf-8")
with (work / "drc.log").open("w", encoding="utf-8") as log:
    subprocess.run([probe.OR, "-no_init", "-exit", str(tcl)], stdout=log, stderr=log, check=True)
markers = re.findall(r"^violation type: (.+)$", report.read_text(encoding="utf-8"), re.M)
if markers:
    print("macro-lead-gap: DRT markers", markers, file=sys.stderr)
    sys.exit(1)
print("macro-lead-gap passed (lead and run merged, 0 DRT markers)")
